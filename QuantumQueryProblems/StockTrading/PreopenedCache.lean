import QuantumQueryProblems.StockTrading.CacheOptimizer
import QuantumQueryProblems.StockTrading.RefinementPlan

/-! Pre-opened cache topology, initialization, and per-block refinement costs. -/

namespace QuantumQueryProblems.StockTrading.Preopened

open CacheTree QuantumQueryComplexity

/-- In the public top part of the tree, both children are already present. -/
def CacheTree.OpenThrough {T Q : Type} : ℕ → CacheTree T Q → Prop
  | 0, _ => True
  | d + 1, .fork l r => OpenThrough d l ∧ OpenThrough d r
  | _ + 1, _ => False

def CacheTree.preopen {T Q : Type} (read : Address → T) (k : ℕ) :
    ℕ → List Bool → CacheTree T Q
  | 0, p => .raw (read (p, k))
  | d + 1, p => .fork (preopen read k d (p ++ [false])) (preopen read k d (p ++ [true]))

def initialAgenda (k : ℕ) : ℕ → List Bool → List Address
  | 0, p => [(p, k)]
  | d + 1, p => initialAgenda k d (p ++ [false]) ++ initialAgenda k d (p ++ [true])

theorem initialAgenda_height_length (k d : ℕ) (p : List Bool) :
    (initialAgenda k d p).map Prod.snd = List.replicate (2 ^ d) k := by
  induction d generalizing p with
  | zero => simp [initialAgenda]
  | succ d ih =>
    simp only [initialAgenda, List.map_append, ih, pow_succ, Nat.mul_two, List.replicate_add]

theorem preopen_congr {T Q : Type} {f g : Address → T} (k d : ℕ) (p : List Bool)
    (he : ∀ a ∈ initialAgenda k d p, f a = g a) :
    (preopen f k d p : CacheTree T Q) = preopen g k d p := by
  induction d generalizing p with
  | zero => simp [preopen, he (p, k) (by simp [initialAgenda])]
  | succ d ih =>
    simp only [preopen, CacheTree.fork.injEq]
    exact ⟨ih _ (fun a ha => he a (List.mem_append_left _ ha)),
      ih _ (fun a ha => he a (List.mem_append_right _ ha))⟩

theorem openThrough_preopen {T Q : Type} (read : Address → T) (k d : ℕ) (p : List Bool) :
    OpenThrough d (preopen (Q := Q) read k d p) := by
  induction d generalizing p with
  | zero => trivial
  | succ d ih => exact ⟨ih _, ih _⟩

theorem preopen_marketCacheOK {P : ℕ} (market : Fin P → Quote)
    (read : Address → RawTile (Fin P)) (k d : ℕ) (p : List Bool)
    (hp : AddressFits P (p, k + d)) :
    MarketCacheOK market (fun _ => false) read (p, k + d) hp (preopen read k d p) := by
  induction d generalizing p with
  | zero => exact idle_cacheOK market read (p, k) hp
  | succ d ih =>
    have hl := ih (p ++ [false]) (fits_child P p (k + d) false hp)
    have hr := ih (p ++ [true]) (fits_child P p (k + d) true hp)
    refine ⟨⟨hl.1, hr.1⟩, ?_⟩
    intro q hq
    cases q with
    | nil => simp at hq
    | cons b q =>
      have he : q.length = k + d := by simpa only [List.length_cons, Nat.add_succ, Nat.succ.injEq] using hq
      cases b
      · simpa [spentDays, preopen, spentAt, cachedChild] using hl.2 q he
      · simpa [spentDays, preopen, spentAt, cachedChild] using hr.2 q he

theorem openThrough_refine {T Q : Type} (read : Address → T) (k d : ℕ) (p : List Bool)
    (old : CacheTree T Q) (ch : List (Change Q)) (ho : OpenThrough d old) :
    OpenThrough d (refine read (k + d) p (some old) ch).1 := by
  induction d generalizing p old ch with
  | zero => trivial
  | succ d ih =>
    cases ch with
    | nil => exact ho
    | cons q qs =>
      cases old with
      | raw _ | spent _ => contradiction
      | fork l r =>
        simp only [Nat.add_succ, refine, cachedChild, Bool.false_eq_true, ite_false, ite_true,
          OpenThrough]
        exact ⟨ih _ _ _ ho.1, ih _ _ _ ho.2⟩

theorem agenda_height_openThrough {T Q : Type} (k d : ℕ) (p : List Bool)
    (old : CacheTree T Q) (ch : List (Change Q)) (ho : OpenThrough d old) :
    ∀ a ∈ agenda (k + d) p (some old) ch, a.2 ≤ k := by
  induction d generalizing p old ch with
  | zero => exact agenda_height_le k p (some old) ch
  | succ d ih =>
    cases ch with
    | nil => simp [agenda]
    | cons q qs =>
      cases old with
      | raw _ | spent _ => contradiction
      | fork l r =>
        intro a ha
        simp only [agenda, cachedChild, Bool.false_eq_true, ite_false, ite_true,
          List.mem_append] at ha
        exact ha.elim (ih _ _ _ ho.1 a) (ih _ _ _ ho.2 a)

/-- Preopening charges a refinement by the block height, not the root height. -/
theorem agenda_cost_openThrough {T Q : Type} [Nonempty T] (k d : ℕ) (p : List Bool)
    (old : CacheTree T Q) (ch : List (Change Q)) (ho : OpenThrough d old)
    (q : ℕ → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hq : ∀ h, q h ≤ G * Real.sqrt 2 ^ h) :
    ((agenda (k + d) p (some old) ch).map (q ∘ Prod.snd)).sum ≤
      (ch.length : ℝ) * (G * shallowSum (fun h => Real.sqrt 2 ^ h) k) := by
  induction d generalizing p old ch with
  | zero =>
    cases ch with
    | nil => simp [agenda]
    | cons a as =>
      let defaultRaw : T := Classical.choice inferInstance
      rw [Nat.add_zero, ← refine_agenda (fun _ => defaultRaw) k p (some old) (a :: as)]
      rw [← List.map_map, refine_heights]
      let ps := ((a :: as).map Prod.fst)
      change ((rawCalls k (some old.shape) ps).map q).sum ≤ _
      have hsum : ((rawCalls k (some old.shape) ps).map q).sum ≤
          G * ((rawCalls k (some old.shape) ps).map fun i => Real.sqrt 2 ^ i).sum := by
        generalize rawCalls k (some old.shape) ps = xs
        induction xs with
        | nil => simp
        | cons i xs ih => simpa [mul_add] using add_le_add (hq i) ih
      have hc := rawCalls_cost (fun i => Real.sqrt 2 ^ i) (by intro; positivity)
        k (some old.shape) ps
      have he : ps.isEmpty = false := rfl
      simp only [he, Bool.false_eq_true, ite_false, add_zero] at hc
      have hm := hsum.trans (mul_le_mul_of_nonneg_left hc hG)
      simpa [ps, mul_left_comm, mul_comm, mul_assoc] using hm
  | succ d ih =>
    cases ch with
    | nil => simp [agenda]
    | cons a as =>
      cases old with
      | raw _ | spent _ => contradiction
      | fork l r =>
        let L := routeWith false (a :: as)
        let R := routeWith true (a :: as)
        have hlen : L.length + R.length = (a :: as).length := by
          have hh := route_lengths ((a :: as).map Prod.fst)
          rwa [← routeWith_paths, ← routeWith_paths, List.length_map,
            List.length_map, List.length_map] at hh
        have hc : (L.length : ℝ) + R.length = ((a :: as).length : ℝ) := by exact_mod_cast hlen
        simp only [agenda, cachedChild, Bool.false_eq_true, ite_false, ite_true,
          List.map_append, List.sum_append]
        change ((agenda (k + d) (p ++ [false]) (some l) L).map (q ∘ Prod.snd)).sum +
          ((agenda (k + d) (p ++ [true]) (some r) R).map (q ∘ Prod.snd)).sum ≤ _
        rw [← hc, add_mul]
        exact add_le_add (ih _ _ _ ho.1) (ih _ _ _ ho.2)

end QuantumQueryProblems.StockTrading.Preopened
