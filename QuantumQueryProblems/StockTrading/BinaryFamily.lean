import QuantumQueryProblems.StockTrading.Unpadding
import QuantumQueryProblems.MinimumCut.Lower.Transfer

/-! # Exact profit of the binary paired-date market -/

namespace QuantumQueryProblems.StockTrading.Lower

open Finset
open QuantumQueryProblems.MinimumCut.Lower (hw ones IsLocal)

def atPair {m n : ℕ} {A : Type} (a₀ : A) (f : Fin m → A) (b : ℕ) (i : Fin n) : A :=
  if h : i.val % 2 = b ∧ i.val / 2 < m then f ⟨i.val / 2, h.2⟩ else a₀

def binaryWord {m n : ℕ} (x : Fin m → Bool) : Fin n → Bool := atPair false x 1

def bit (x : Bool) : ℤ := if x then 1 else 0

def binaryQuote (x : Bool) : Quote := ⟨bit x, bit x, true, true⟩

def binaryMarket {m n : ℕ} (x : Fin m → Bool) : Fin n → Quote :=
  binaryQuote ∘ binaryWord x

def pairHold {m n : ℕ} (s : Finset (Fin m)) : Holdings n :=
  atPair false (fun j => decide (j ∈ s)) 1

theorem binaryWord_local {m n : ℕ} (hm : 0 < m) :
    IsLocal (binaryWord (m := m) (n := n)) := by
  intro i
  by_cases h : i.val % 2 = 1 ∧ i.val / 2 < m
  · exact ⟨⟨i.val / 2, h.2⟩, id, fun z => by simp [binaryWord, atPair, h]⟩
  · exact ⟨⟨0, hm⟩, fun _ => false, fun z => by simp [binaryWord, atPair, h]⟩

theorem sum_atPair {m n b : ℕ} (hn : 2 * m ≤ n) (hb : b < 2)
    {A : Type} [AddCommMonoid A] (f : Fin m → A) :
    (∑ i : Fin n, atPair 0 f b i) = ∑ j : Fin m, f j := by
  let e : Fin m ↪ Fin n :=
    ⟨fun j => ⟨2 * j.val + b, by have := j.isLt; omega⟩,
      fun u v h => Fin.ext (by have he := congrArg Fin.val h; dsimp at he; omega)⟩
  let g := atPair (n := n) 0 f b
  have he (j : Fin m) : g (e j) = f j := by
    have hm : (2 * j.val + b) % 2 = b := by omega
    have hd : (2 * j.val + b) / 2 = j.val := by omega
    have hj : (e j).val = 2 * j.val + b := rfl
    simp [g, atPair, hj, hm, hd, j.isLt]
  calc
    _ = ∑ i ∈ Finset.univ.map e, g i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hh : ¬(i.val % 2 = b ∧ i.val / 2 < m) := by
        intro hh
        apply hi
        refine Finset.mem_map.mpr ⟨⟨i.val / 2, hh.2⟩, Finset.mem_univ _, Fin.ext ?_⟩
        change 2 * (i.val / 2) + b = i.val
        omega
      simp [g, atPair, hh]
    _ = _ := by rw [Finset.sum_map]; exact Finset.sum_congr rfl (fun j _ => he j)

theorem pairHold_legal {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (s : Finset (Fin m)) :
    Legal (binaryMarket x) (pairHold (n := n) s) := by
  refine ⟨by simp [pairHold, atPair], ?_, ?_⟩
  · have h : ¬ n / 2 < m := by omega
    simp [pairHold, atPair, h]
  · intro i
    cases he : pairHold s i.castSucc <;> cases hf : pairHold s i.succ <;>
      simp [he, hf, binaryMarket, binaryQuote, Quote.allows]

private theorem after_pairHold {m n : ℕ} (s : Finset (Fin m)) (i : Fin n) :
    pairHold s i.succ = atPair false (fun j => decide (j ∈ s)) 0 i := by
  have hp : (i.val + 1) % 2 = 1 ↔ i.val % 2 = 0 := by omega
  by_cases he : i.val % 2 = 0
  · have hd : (i.val + 1) / 2 = i.val / 2 := by omega
    simp [pairHold, atPair, hp, he, hd]
  · simp [pairHold, atPair, hp, he]

theorem pairHold_changes {m n : ℕ} (hn : 2 * m ≤ n) (s : Finset (Fin m)) :
    changes (pairHold (n := n) s) = 2 * s.card := by
  classical
  let f := fun j : Fin m => if j ∈ s then (1 : ℕ) else 0
  have h (i : Fin n) : (if pairHold s i.castSucc = pairHold s i.succ then 0 else 1) =
      atPair 0 f 1 i + atPair 0 f 0 i := by
    rw [after_pairHold]
    change (if atPair false (fun j => decide (j ∈ s)) 1 i =
      atPair false (fun j => decide (j ∈ s)) 0 i then 0 else 1) = _
    simp only [atPair]
    split_ifs <;> simp_all [f] <;> omega
  unfold changes
  simp_rw [h]
  rw [Finset.sum_add_distrib, sum_atPair hn (by decide : 1 < 2),
    sum_atPair hn (by decide : 0 < 2)]
  have hf : (∑ j : Fin m, f j) = s.card := by
    simp [f, ← Finset.sum_filter]
  rw [hf]
  omega

theorem pairHold_gain {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (s : Finset (Fin m)) :
    gain (binaryMarket x) (pairHold (n := n) s) = ((s ∩ ones x).card : ℤ) := by
  classical
  let f := fun j : Fin m => if j ∈ s then bit (x j) else 0
  have h (i : Fin n) : (binaryMarket x i).reward (pairHold s i.castSucc) (pairHold s i.succ) =
      atPair 0 f 1 i := by
    rw [after_pairHold]
    change (binaryQuote (atPair false x 1 i)).reward
      (atPair false (fun j => decide (j ∈ s)) 1 i)
      (atPair false (fun j => decide (j ∈ s)) 0 i) = _
    simp only [atPair]
    split_ifs <;> simp_all [binaryQuote, Quote.reward, bit, f] <;> omega
  unfold gain
  simp_rw [h]
  rw [sum_atPair hn (by decide : 1 < 2)]
  have hf (j : Fin m) : f j = if j ∈ s ∩ ones x then (1 : ℤ) else 0 := by
    by_cases h : j ∈ s <;> cases he : x j <;> simp [f, bit, h, he, ones]
  simp_rw [hf]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun j => j ∈ s ∩ ones x) = s ∩ ones x := by
    ext j; simp
  rw [hs]
  simp

theorem binary_gain_le_weight {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (h : Holdings n) :
    gain (binaryMarket x) h ≤ (hw x : ℤ) := by
  have h₁ : gain (binaryMarket x) h ≤ ∑ i : Fin n, atPair 0 (bit ∘ x) 1 i := by
    apply Finset.sum_le_sum
    intro i _
    have hprice : bit (binaryWord x i) = atPair 0 (bit ∘ x) 1 i := by
      unfold binaryWord atPair
      split <;> simp [bit]
    rw [← hprice]
    cases hp : binaryWord x i <;> cases hb : h i.castSucc <;> cases hs : h i.succ <;>
      simp [binaryMarket, binaryQuote, Quote.reward, bit, hp, hb, hs]
  rw [sum_atPair hn (by decide : 1 < 2)] at h₁
  simpa [bit, hw, ones, ← Finset.sum_filter] using h₁

theorem binary_gain_le_trades {m n : ℕ} (x : Fin m → Bool) (h : Holdings n) (k : ℕ)
    (hl : Legal (binaryMarket x) h) (hc : changes h = 2 * k) :
    gain (binaryMarket x) h ≤ (k : ℤ) := by
  have hs : (∑ i : Fin n, bit (h i.castSucc)) = ∑ i : Fin n, bit (h i.succ) := by
    have h₁ := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => bit (h i))
    have h₂ := Fin.sum_univ_succ (fun i : Fin (n + 1) => bit (h i))
    simp only [hl.1, hl.2.1, bit, Bool.false_eq_true, ite_false, add_zero, zero_add] at h₁ h₂
    exact h₁.symm.trans h₂
  have hp (i : Fin n) :
      2 * (binaryMarket x i).reward (h i.castSucc) (h i.succ) ≤
        (if h i.castSucc = h i.succ then (0 : ℤ) else 1) +
          bit (h i.castSucc) - bit (h i.succ) := by
    cases hp : binaryWord x i <;> cases hb : h i.castSucc <;> cases he : h i.succ <;>
      simp [binaryMarket, binaryQuote, Quote.reward, bit, hp, hb, he]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hp i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs,
    add_sub_cancel_right] at hh
  have hc' : (∑ i : Fin n, if h i.castSucc = h i.succ then (0 : ℤ) else 1) = 2 * (k : ℤ) := by
    exact_mod_cast hc
  rw [hc'] at hh
  exact le_of_mul_le_mul_left (show 2 * gain (binaryMarket x) h ≤ 2 * (k : ℤ) from hh)
    (by decide : (0 : ℤ) < 2)

theorem exact_binary_exists {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool)
    (t : ℕ) (ht : t ≤ m) :
    ∃ h : Holdings n, Legal (binaryMarket x) h ∧ changes h = 2 * t ∧
      gain (binaryMarket x) h = (min t (hw x) : ℕ) := by
  classical
  obtain ⟨s, hs, hw⟩ : ∃ s : Finset (Fin m), s.card = t ∧ (s ∩ ones x).card = min t (hw x) := by
    by_cases he : t ≤ hw x
    · obtain ⟨s, hsub, hc⟩ := Finset.exists_subset_card_eq (show t ≤ (ones x).card from he)
      exact ⟨s, hc, by rw [Finset.inter_eq_left.mpr hsub, hc, min_eq_left he]⟩
    · obtain ⟨s, hsub, _, hc⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (ones x)) (show (ones x).card ≤ t from le_of_not_ge he) (by simpa using ht)
      exact ⟨s, hc, by rw [Finset.inter_eq_right.mpr hsub, min_eq_right (by omega : hw x ≤ t)]; rfl⟩
  exact ⟨pairHold s, pairHold_legal hn x s, (pairHold_changes hn s).trans (by rw [hs]),
    (pairHold_gain hn x s).trans (by rw [hw])⟩

theorem exact_binary_profit {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool)
    (t : ℕ) (ht : t ≤ m) (h : Holdings n) (ho : OptimalAt (binaryMarket x) t h) :
    gain (binaryMarket x) h = (min t (hw x) : ℕ) := by
  obtain ⟨g, hg, hc, hv⟩ := exact_binary_exists hn x t ht
  apply le_antisymm
  · push_cast
    exact le_min (binary_gain_le_trades x h t ho.1 ho.2.1) (binary_gain_le_weight hn x h)
  · rw [← hv]
    exact ho.2.2 g hg hc

theorem capped_binary_profit {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool)
    (t : ℕ) (h : Holdings n) (hl : Legal (binaryMarket x) h)
    (hc : ∃ j ≤ t, changes h = 2 * j)
    (ho : ∀ j ≤ t, ∀ g : Holdings n, Legal (binaryMarket x) g → changes g = 2 * j →
      gain (binaryMarket x) g ≤ gain (binaryMarket x) h) :
    gain (binaryMarket x) h = (min t (hw x) : ℕ) := by
  obtain ⟨g, hg, hcg, hvg⟩ := exact_binary_exists hn x (min t m) (min_le_right _ _)
  have hwle : hw x ≤ m := by simpa [hw] using Finset.card_le_univ (ones x)
  have he : min (min t m) (hw x) = min t (hw x) := by rw [min_assoc, min_eq_right hwle]
  apply le_antisymm
  · obtain ⟨j, hj, hcj⟩ := hc
    push_cast
    exact le_min ((binary_gain_le_trades x h j hl hcj).trans (by exact_mod_cast hj))
      (binary_gain_le_weight hn x h)
  · rw [← he, ← hvg]
    exact ho _ (min_le_left _ _) g hg hcg

end QuantumQueryProblems.StockTrading.Lower
