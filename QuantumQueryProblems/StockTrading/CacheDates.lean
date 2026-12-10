import QuantumQueryProblems.StockTrading.AddressOracle
import QuantumQueryProblems.StockTrading.SpentSweep

/-!
# The stock refinement updates the correct dates, not just paths
-/

namespace QuantumQueryProblems.StockTrading.Preopened

def bitNumber (b : Bool) : ℕ := if b then 1 else 0

private theorem pathValue_acc (p : List Bool) (a : ℕ) :
    p.foldl (fun a b => 2 * a + bitNumber b) a = a * 2 ^ p.length + pathValue p := by
  induction p generalizing a with
  | nil => simp [pathValue]
  | cons x p ih =>
    change p.foldl (fun a b => 2 * a + bitNumber b) (2 * a + bitNumber x) =
      a * 2 ^ (p.length + 1) +
        p.foldl (fun a b => 2 * a + bitNumber b) (2 * 0 + bitNumber x)
    rw [ih, ih, pow_succ]
    ring

theorem pathValue_cons (x : Bool) (p : List Bool) :
    pathValue (x :: p) = bitNumber x * 2 ^ p.length + pathValue p := by
  simpa only [pathValue, bitNumber, List.foldl_cons, mul_zero, zero_add] using pathValue_acc p (bitNumber x)

theorem pathValue_lt (p : List Bool) : pathValue p < 2 ^ p.length := by
  induction p with
  | nil => decide
  | cons b p ih =>
    rw [pathValue_cons, List.length_cons, pow_succ]
    cases b <;> simp [bitNumber] <;> omega

def localPath : ℕ → ℕ → List Bool
  | 0, _ => []
  | h+1, i =>
    if i < 2 ^ h then false :: localPath h i
    else true :: localPath h (i - 2 ^ h)

@[simp] theorem localPath_length (h i : ℕ) : (localPath h i).length = h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [localPath]; split <;> simp [ih]

theorem localPath_value {h i : ℕ} (hi : i < 2 ^ h) :
    pathValue (localPath h i) = i := by
  induction h generalizing i with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hi; simp [localPath, pathValue, hi]
  | succ h ih =>
    simp only [localPath]
    split
    · rename_i hc
      rw [pathValue_cons, localPath_length, ih hc]
      simp [bitNumber]
    · rename_i hc
      have hs : i - 2 ^ h < 2 ^ h := by rw [pow_succ] at hi; omega
      rw [pathValue_cons, localPath_length, ih hs]
      simp [bitNumber]
      omega

theorem localPath_roundtrip (p : List Bool) : localPath p.length (pathValue p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have hbound := pathValue_lt p
    rw [pathValue_cons, List.length_cons, localPath]
    cases b
    · simp [bitNumber, hbound, ih]
    · have hnot : ¬1 * 2 ^ p.length + pathValue p < 2 ^ p.length := by omega
      rw [bitNumber]
      simp only [Bool.true_eq, ite_true, hnot, ite_false]
      rw [show 1 * 2 ^ p.length + pathValue p - 2 ^ p.length = pathValue p by omega, ih]

def CacheTree.dayAt {P : ℕ} (a : CacheTree.Address) (ha : AddressFits P a)
    (p : List Bool) (hp : p.length = a.2) : Fin P :=
  tileIndex a ha ⟨pathValue p, hp ▸ pathValue_lt p⟩

/-- Convert an absolute day into a change request if it belongs to the tile. -/
def CacheTree.dateRequest {P : ℕ} (market : Fin P → Quote) (a : CacheTree.Address)
    (d : Fin P) : Option (CacheTree.Change Quote) :=
  let base := pathValue a.1 * 2 ^ a.2
  if base ≤ d.val ∧ d.val < base + 2 ^ a.2 then
    some (localPath a.2 (d.val - base), market d)
  else none

def CacheTree.dateRequests {P : ℕ} (market : Fin P → Quote) (a : CacheTree.Address)
    (ds : List (Fin P)) : List (CacheTree.Change Quote) :=
  ds.filterMap (CacheTree.dateRequest market a)

theorem CacheTree.dateRequests_length {P : ℕ} (market : Fin P → Quote)
    (a : CacheTree.Address) (ds : List (Fin P)) :
    (dateRequests market a ds).length ≤ ds.length :=
  List.length_filterMap_le _ _

theorem CacheTree.dateRequests_paths {P : ℕ} (market : Fin P → Quote)
    (a : CacheTree.Address) (ds : List (Fin P)) :
    ∀ q ∈ dateRequests market a ds, q.1.length = a.2 := by
  intro q hq
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hq
  unfold dateRequest at hd
  dsimp only at hd
  split at hd
  · cases hd
    simp
  · contradiction

private theorem requested_hit {Q : Type} (p path : List Bool) (q : Q)
    (xs : List (CacheTree.Change Q)) (he : path = p) :
    CacheTree.requested p ((path,q) :: xs) = some q := by
  subst path
  simp [CacheTree.requested]

private theorem requested_miss {Q : Type} (p path : List Bool) (q : Q)
    (xs : List (CacheTree.Change Q)) (he : path ≠ p) :
    CacheTree.requested p ((path,q) :: xs) = CacheTree.requested p xs := by
  simp [CacheTree.requested, he]

theorem CacheTree.requested_dateRequests {P : ℕ} (market : Fin P → Quote)
    (a : CacheTree.Address) (ha : AddressFits P a) (ds : List (Fin P))
    (p : List Bool) (hp : p.length = a.2) :
    requested p (dateRequests market a ds) =
      if dayAt a ha p hp ∈ ds then some (market (dayAt a ha p hp)) else none := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    let offset := pathValue a.1 * 2 ^ a.2
    let day := dayAt a ha p hp
    have hval : day.val = offset + pathValue p := rfl
    have hv : pathValue p < 2 ^ a.2 := hp ▸ pathValue_lt _
    have hp' : localPath a.2 (pathValue p) = p := by rw [← hp, localPath_roundtrip]
    by_cases he : offset ≤ d.val ∧ d.val < offset + 2 ^ a.2
    · have hreq : dateRequest market a d =
          some (localPath a.2 (d.val - offset), market d) := by
        exact ite_eq_left he
      have heq : localPath a.2 (d.val - offset) = p ↔ d = day := by
        constructor
        · intro hz
          have hl := congrArg pathValue hz
          rw [localPath_value (show d.val - offset < 2 ^ a.2 by omega)] at hl
          exact Fin.ext (show d.val = day.val by omega)
        · intro hz
          rw [hz,hval, Nat.add_sub_cancel_left]
          exact hp'
      simp only [dateRequests, List.filterMap_cons, hreq]
      change (requested p ((localPath a.2 (d.val - offset), market d) :: dateRequests market a ds)) =
        if day ∈ d :: ds then some (market day) else none
      by_cases hd : d = day
      · have hpath := heq.mpr hd
        rw [requested_hit _ _ _ _ hpath, hd]
        simp
      · have hpath := fun hp => hd (heq.mp hp)
        rw [requested_miss _ _ _ _ hpath]
        simpa only [List.mem_cons, Ne.symm hd, false_or, day] using ih
    · have hreq : dateRequest market a d = none := by exact ite_eq_right he
      have hd : d ≠ day := by
        intro hz
        have hdz := congrArg Fin.val hz
        omega
      simp only [dateRequests, List.filterMap_cons, hreq]
      change requested p (dateRequests market a ds) = if day ∈ d :: ds then some (market day) else none
      simpa only [List.mem_cons, Ne.symm hd, false_or, day] using ih

/-- Static raw correctness and exact correspondence between spent leaves
and holding transitions, for every day in the chosen block. -/
def CacheTree.MarketCacheOK {P : ℕ} (market : Fin P → Quote) (holding : Holdings P)
    (raw : Address → RawTile (Fin P)) (a : Address) (ha : AddressFits P a)
    (t : CacheTree (RawTile (Fin P)) Quote) : Prop :=
  RawOK raw a.2 a.1 t ∧
    ∀ p (hp : p.length = a.2),
      spentAt p (some t) = if dayAt a ha p hp ∈ spentDays holding
        then some (market (dayAt a ha p hp)) else none

theorem CacheTree.idle_cacheOK {P : ℕ} (market : Fin P → Quote) (raw : Address → RawTile (Fin P))
    (a : Address) (ha : AddressFits P a) :
    MarketCacheOK market (fun _ => false) raw a ha (.raw (raw a)) := by
  refine ⟨by rcases a with ⟨path,height⟩; cases height <;> rfl, fun p hp => ?_⟩
  simp [spentDays]

/-- A legal stock flip preserves raw correctness and adds precisely the new
transition quotes in each affected block (and makes no change in others). -/
theorem CacheTree.refine_marketCacheOK {P : ℕ} {market : Fin P → Quote} {holding : Holdings P}
    {raw : Address → RawTile (Fin P)} {a : Address} {ha : AddressFits P a}
    {t : CacheTree (RawTile (Fin P)) Quote} {i j : Fin P}
    (hok : MarketCacheOK market holding raw a ha t) (he : Eligible market holding i j) :
    MarketCacheOK market (dayFlip holding i j) raw a ha
      (refine raw a.2 a.1 (some t) (dateRequests market a [i,j])).1 := by
  refine ⟨refine_rawOK raw _ _ _ _ (by simpa using hok.1), fun p hp => ?_⟩
  rw [spentAt_refine raw _ _ _ _ _ hp (dateRequests_paths _ _ _),
    requested_dateRequests _ _ ha _ _ hp, hok.2 p hp, spentDays_dayFlip he]
  by_cases hi : dayAt a ha p hp = i
  · simp [hi]
  · by_cases hj : dayAt a ha p hp = j <;> simp [hi,hj]

/-- All calls made by a refinement lie at or below its initial height. -/
theorem CacheTree.agenda_height_le {T Q : Type} (h : ℕ) (p : List Bool)
    (old : Option (CacheTree T Q)) (ps : List (Change Q)) :
    ∀ a ∈ agenda h p old ps, a.2 ≤ h := by
  induction h generalizing p old ps with
  | zero => cases ps <;> cases old <;> simp [agenda]
  | succ h ih =>
    cases ps with
    | nil => cases old <;> simp [agenda]
    | cons q qs =>
      intro a ha
      simp only [agenda, List.mem_append] at ha
      exact ((ha.elim (fun hl => ih _ _ _ a hl) fun hr => ih _ _ _ a hr)).trans (Nat.le_succ _)

theorem CacheTree.exists_path_for_day {P : ℕ} (a : Address) (ha : AddressFits P a) (d : Fin P)
    (hd : pathValue a.1 * 2 ^ a.2 ≤ d.val)
    (hu : d.val < pathValue a.1 * 2 ^ a.2 + 2 ^ a.2) :
    ∃ p : List Bool, ∃ hp : p.length = a.2, dayAt a ha p hp = d := by
  let i := d.val - pathValue a.1 * 2 ^ a.2
  have hi : i < 2 ^ a.2 := by dsimp [i]; omega
  refine ⟨localPath a.2 i, localPath_length _ _, Fin.ext ?_⟩
  change pathValue a.1 * 2 ^ a.2 + pathValue (localPath a.2 i) = d.val
  rw [localPath_value hi]
  dsimp [i]
  omega

/-- In a valid stock cache, every raw tile is transition-free. -/
theorem CacheTree.raw_cache_is_clear {P : ℕ} {market : Fin P → Quote} {holding : Holdings P}
    {raw : Address → RawTile (Fin P)} {a : Address} {ha : AddressFits P a} {payload : RawTile (Fin P)}
    (hok : MarketCacheOK market holding raw a ha (.raw payload)) (d : Fin P)
    (hd : pathValue a.1 * 2 ^ a.2 ≤ d.val)
    (hu : d.val < pathValue a.1 * 2 ^ a.2 + 2 ^ a.2) :
    holding d.castSucc = holding d.succ := by
  obtain ⟨p,hp,hdate⟩ := exists_path_for_day a ha d hd hu
  have hc := hok.2 p hp
  rw [hdate, spentAt_raw] at hc
  by_contra he
  have hm : d ∈ spentDays holding := by simp [spentDays, he]
  simp [hm] at hc

theorem CacheTree.dayAt_child {P ht : ℕ} (p tail : List Bool) (b : Bool)
    (hf : AddressFits P (p,ht+1)) (hl : tail.length = ht) :
    dayAt (p,ht+1) hf (b :: tail) (by simp [hl]) =
      dayAt (p ++ [b],ht) (fits_child P p ht b hf) tail hl := by
  apply Fin.ext
  change pathValue p * 2 ^ (ht + 1) + pathValue (b :: tail) =
    pathValue (p ++ [b]) * 2 ^ ht + pathValue tail
  rw [pathValue_cons, pathValue_snoc, hl, pow_succ]
  change _ + (_ * _ + _) = (2 * pathValue p + bitNumber b) * _ + _
  ring

/-- The global stock cache invariant restricts to each of a fork's two
addressed children, so the semantic sweep can proceed by structural induction. -/
theorem CacheTree.marketCache_child {P ht : ℕ}
    {market : Fin P → Quote} {holding : Holdings P} {raw : Address → RawTile (Fin P)}
    {p : List Bool} {hf : AddressFits P (p,ht+1)} {l r : CacheTree (RawTile (Fin P)) Quote}
    (hok : MarketCacheOK market holding raw (p,ht+1) hf (.fork l r)) (b : Bool) :
    MarketCacheOK market holding raw (p ++ [b],ht) (fits_child P p ht b hf)
      (if b then r else l) := by
  have hraw : RawOK raw ht (p ++ [false]) l ∧ RawOK raw ht (p ++ [true]) r := hok.1
  constructor
  · cases b
    · exact hraw.1
    · exact hraw.2
  · intro tail hl
    have he := hok.2 (b :: tail) (show (b :: tail).length = ht + 1 by simp [hl])
    rw [dayAt_child p tail b hf hl] at he
    exact he

end QuantumQueryProblems.StockTrading.Preopened
