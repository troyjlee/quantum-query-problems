import QuantumQueryProblems.StockTrading.FlipScore

/-!
# Finding a legal ordered pair
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

def leftAllowed (market : Fin n → Quote) (h : Holdings n) (a : Fin n) : Prop :=
  (market a).allows (h a.castSucc) (!h a.succ) = true

def rightAllowed (market : Fin n → Quote) (h : Holdings n) (b : Fin n) : Prop :=
  (market b).allows (!h b.castSucc) (h b.succ) = true

def reversible (market : Fin n → Quote) (h : Holdings n) (i : Fin n) : Prop :=
  (market i).allows (!h i.castSucc) (!h i.succ) = true

/-- A candidate has two allowed nontransition endpoints and no interior barrier. -/
def Eligible (market : Fin n → Quote) (h : Holdings n) (a b : Fin n) : Prop :=
  a < b ∧ h a.castSucc = h a.succ ∧ h b.castSucc = h b.succ ∧
    leftAllowed market h a ∧ rightAllowed market h b ∧
    ∀ i : Fin n, a < i → i < b → reversible market h i

theorem legal_dayFlip_iff {market : Fin n → Quote} {h : Holdings n} (hh : Legal market h)
    {a b : Fin n} (hab : a < b) :
    Legal market (dayFlip h a b) ↔ leftAllowed market h a ∧ rightAllowed market h b ∧
      ∀ i : Fin n, a < i → i < b → reversible market h i := by
  constructor
  · intro hf
    refine ⟨?_, ?_, fun i hai hib => ?_⟩
    · simpa [leftAllowed, dayFlip_left, dayFlip_right, hab] using hf.2.2 a
    · simpa [rightAllowed, dayFlip_left, dayFlip_right, hab] using hf.2.2 b
    · simpa [reversible, dayFlip_left, dayFlip_right, hai, hai.le, hib, hib.le] using hf.2.2 i
  · rintro ⟨ha, hb, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [flip] using hh.1
    · have hnot : ¬Fin.last n < b.succ := not_lt_of_ge (Fin.le_last _)
      simpa [flip, hnot] using hh.2.1
    · intro i
      rcases lt_trichotomy i a with hia | rfl | hai
      · exact
          (by simpa [dayFlip_left, dayFlip_right, not_lt_of_ge hia.le, not_le_of_gt hia]
            using hh.2.2 i)
      · simpa [leftAllowed, dayFlip_left, dayFlip_right, hab] using ha
      · rcases lt_trichotomy i b with hib | rfl | hbi
        · simpa [reversible, dayFlip_left, dayFlip_right, hai, hai.le, hib, hib.le]
            using hi i hai hib
        · simpa [rightAllowed, dayFlip_left, dayFlip_right, hab] using hb
        · simpa [dayFlip_left, dayFlip_right, not_le_of_gt hbi, not_lt_of_ge hbi.le]
            using hh.2.2 i

theorem eligible_iff (market : Fin n → Quote) {h : Holdings n} (hh : Legal market h)
    (a b : Fin n) :
    Eligible market h a b ↔ a < b ∧ Legal market (dayFlip h a b) ∧
      changes (dayFlip h a b) = changes h + 2 := by
  constructor
  · rintro ⟨hab, ha, hb, hl, hr, hi⟩
    exact ⟨hab, (legal_dayFlip_iff hh hab).mpr ⟨hl, hr, hi⟩,
      (changes_dayFlip_add_two_iff h hab).mpr ⟨ha, hb⟩⟩
  · rintro ⟨hab, hl, hc⟩
    obtain ⟨ha, hb⟩ := (changes_dayFlip_add_two_iff h hab).mp hc
    obtain ⟨hla, hlb, hli⟩ := (legal_dayFlip_iff hh hab).mp hl
    exact ⟨hab, ha, hb, hla, hlb, hli⟩

end QuantumQueryProblems.StockTrading
