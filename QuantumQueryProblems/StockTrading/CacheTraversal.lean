import QuantumQueryProblems.StockTrading.PreopenedLedger

/-!
# Concrete immutable-cache refinement and its raw-call trace
-/

namespace QuantumQueryProblems.StockTrading.Preopened

inductive CacheTree (T Q : Type) where
  | raw (summary : T)
  | spent (quote : Q)
  | fork (left right : CacheTree T Q)

namespace CacheTree

variable {T Q : Type}

def shape : CacheTree T Q → Shape
  | .raw _ | .spent _ => .tile
  | .fork l r => .fork l.shape r.shape

def cachedChild (side : Bool) (old : Option (CacheTree T Q)) : Option (CacheTree T Q) :=
  match old with
  | some (.fork l r) => some (if side then r else l)
  | _ => none

theorem shape_child (side : Bool) (old : Option (CacheTree T Q)) :
    (cachedChild side old).map shape = child side (old.map shape) := by
  cases old with
  | none => rfl
  | some old => cases old <;> cases side <;> rfl

abbrev Change (Q : Type) := List Bool × Q

def routeWith (side : Bool) : List (Change Q) → List (Change Q)
  | [] => []
  | p :: ps =>
      if p.1.headD false = side then (p.1.tail, p.2) :: routeWith side ps else routeWith side ps

theorem routeWith_paths (side : Bool) (ps : List (Change Q)) :
    (routeWith side ps).map Prod.fst = route side (ps.map Prod.fst) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [routeWith, List.map_cons, route]
    split <;> simp_all

abbrev Address := List Bool × ℕ

/-- Refine only where the chosen paths enter. The loader is evaluated in
exactly the branch that emits a raw request. Spent quote reads are supplied
separately by the caller. -/
def refine (load : Address → T) :
    (h : ℕ) → List Bool → Option (CacheTree T Q) → List (Change Q) →
      CacheTree T Q × List Address
  | h, basePath, old, [] =>
    match old with
    | none => (.raw (load (basePath, h)), [(basePath, h)])
    | some t => (t, [])
  | 0, _, _, p :: _ => (.spent p.2, [])
  | h + 1, basePath, old, p :: ps =>
    let l := refine load h (basePath ++ [false]) (cachedChild false old) (routeWith false (p :: ps))
    let r := refine load h (basePath ++ [true]) (cachedChild true old) (routeWith true (p :: ps))
    (.fork l.1 r.1, l.2 ++ r.2)

/-- The concrete traversal has the abstract worst-case ledger on every
branch, including malformed requests. -/
theorem refine_heights (load : Address → T) (h : ℕ) (basePath : List Bool)
    (old : Option (CacheTree T Q)) (ps : List (Change Q)) :
    (refine load h basePath old ps).2.map Prod.snd = rawCalls h (old.map shape) (ps.map Prod.fst) := by
  induction h generalizing basePath old ps with
  | zero =>
    cases ps with
    | nil => cases old <;> rfl
    | cons p ps => rfl
  | succ h ih =>
    cases ps with
    | nil => cases old <;> rfl
    | cons p ps =>
      simp only [refine, List.map_append, List.map_cons, rawCalls, ih, routeWith_paths, shape_child]

/-- Static correctness of each cached raw summary at its own dyadic address. -/
def RawOK (truth : Address → T) : ℕ → List Bool → CacheTree T Q → Prop
  | h, basePath, .raw x => x = truth (basePath, h)
  | h, _, .spent _ => h = 0
  | 0, _, .fork _ _ => False
  | h + 1, basePath, .fork l r =>
    RawOK truth h (basePath ++ [false]) l ∧ RawOK truth h (basePath ++ [true]) r

theorem rawOK_child {truth : Address → T} {h : ℕ} {basePath : List Bool}
    {old : Option (CacheTree T Q)} (side : Bool)
    (ho : ∀ t ∈ old, RawOK truth (h + 1) basePath t) :
    ∀ t ∈ cachedChild side old, RawOK truth h (basePath ++ [side]) t := by
  cases old with
  | none => simp [cachedChild]
  | some old =>
    have hok := ho old (by simp)
    cases old with
    | raw x => simp [cachedChild]
    | spent q => simp [cachedChild]
    | fork l r =>
      have hh : RawOK truth h (basePath ++ [false]) l ∧
          RawOK truth h (basePath ++ [true]) r := hok
      cases side
      · simpa [cachedChild] using hh.1
      · simpa [cachedChild] using hh.2

theorem refine_rawOK (truth : Address → T) (h : ℕ) (basePath : List Bool)
    (old : Option (CacheTree T Q)) (ps : List (Change Q))
    (ho : ∀ t ∈ old, RawOK truth h basePath t) :
    RawOK truth h basePath (refine truth h basePath old ps).1 := by
  induction h generalizing basePath old ps with
  | zero =>
    cases ps with
    | nil => cases old <;> simp_all [refine, RawOK]
    | cons p ps => rfl
  | succ h ih =>
    cases ps with
    | nil => cases old <;> simp_all [refine, RawOK]
    | cons p ps =>
      exact ⟨ih _ _ _ (rawOK_child false ho), ih _ _ _ (rawOK_child true ho)⟩

/-- The trace depends only on the shape and requested endpoints. -/
def agenda : ℕ → List Bool → Option (CacheTree T Q) → List (Change Q) → List Address
  | h, basePath, old, [] => if old.isSome then [] else [(basePath, h)]
  | 0, _, _, _ :: _ => []
  | h + 1, basePath, old, p :: ps =>
    agenda h (basePath ++ [false]) (cachedChild false old) (routeWith false (p :: ps)) ++
      agenda h (basePath ++ [true]) (cachedChild true old) (routeWith true (p :: ps))

theorem refine_agenda (load : Address → T) (h : ℕ) (basePath : List Bool)
    (old : Option (CacheTree T Q)) (ps : List (Change Q)) :
    (refine load h basePath old ps).2 = agenda h basePath old ps := by
  induction h generalizing basePath old ps with
  | zero =>
    cases ps with
    | nil => cases old <;> rfl
    | cons p ps => rfl
  | succ h ih =>
    cases ps with
    | nil => cases old <;> rfl
    | cons p ps => simp only [refine, agenda, ih]

/-- Reading the agenda and replaying it is sufficient. The traversal
does not use any loader result whose address is absent from the agenda. -/
theorem refine_congr {load load' : Address → T} (h : ℕ) (basePath : List Bool)
    (old : Option (CacheTree T Q)) (ps : List (Change Q))
    (he : ∀ a ∈ agenda h basePath old ps, load a = load' a) :
    refine load h basePath old ps = refine load' h basePath old ps := by
  induction h generalizing basePath old ps with
  | zero =>
    cases ps with
    | nil =>
      cases old with
      | none =>
        have hq := he (basePath, 0) (by simp [agenda])
        simp [refine, hq]
      | some t => rfl
    | cons p ps => rfl
  | succ h ih =>
    cases ps with
    | nil =>
      cases old with
      | none =>
        have hq := he (basePath, h + 1) (by simp [agenda])
        simp [refine, hq]
      | some t => rfl
    | cons p ps =>
      have hl := ih (basePath ++ [false]) (cachedChild false old) (routeWith false (p :: ps))
        (fun a ha => he a (List.mem_append_left _ ha))
      have hr := ih (basePath ++ [true]) (cachedChild true old) (routeWith true (p :: ps))
        (fun a ha => he a (List.mem_append_right _ ha))
      simp only [refine, hl, hr]

/-- The transition quote at a full leaf address, if already selected. -/
def spentAt : List Bool → Option (CacheTree T Q) → Option Q
  | [], some (.spent q) => some q
  | [], _ => none
  | side :: ps, old => spentAt ps (cachedChild side old)

@[simp] theorem spentAt_none (p : List Bool) :
    spentAt p (none : Option (CacheTree T Q)) = none := by
  induction p with
  | nil => rfl
  | cons s ps ih => exact ih

@[simp] theorem spentAt_raw (p : List Bool) (x : T) :
    spentAt p (some (.raw x) : Option (CacheTree T Q)) = none := by
  cases p with
  | nil => rfl
  | cons s ps => exact spentAt_none ps

/-- The quote requested for an address, with the first occurrence winning
if a malformed list repeats an address. -/
def requested (p : List Bool) (changes : List (Change Q)) : Option Q :=
  (changes.find? (fun ch => decide (ch.1 = p))).map Prod.snd

theorem requested_route (s : Bool) (p : List Bool) (ps : List (Change Q))
    (hps : ∀ ch ∈ ps, ch.1 ≠ []) :
    requested p (routeWith s ps) = requested (s :: p) ps := by
  induction ps with
  | nil => rfl
  | cons ch ps ih =>
    obtain ⟨path, q⟩ := ch
    have hne := hps (path,q) List.mem_cons_self
    have ht := ih (fun ch hg => hps ch (List.mem_cons_of_mem _ hg))
    cases path with
    | nil => contradiction
    | cons side tail =>
      by_cases hs : side = s
      · subst side
        simp only [routeWith, List.headD_cons, List.tail_cons, ite_true, Prod.fst]
        by_cases ht' : tail = p
        · simp [requested, ht']
        · simpa [requested, ht'] using ht
      · simp [routeWith, hs, requested] at *
        exact ht

theorem routeWith_length (s : Bool) (ps : List (Change Q)) (h : ℕ)
    (hp : ∀ ch ∈ ps, ch.1.length = h + 1) :
    ∀ ch ∈ routeWith s ps, ch.1.length = h := by
  induction ps with
  | nil => simp [routeWith]
  | cons ch ps ih =>
    have htail := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    intro a ha
    by_cases hs : ch.1.headD false = s
    · simp only [routeWith, hs, ite_true, List.mem_cons] at ha
      rcases ha with rfl | ha
      · have hh := hp ch List.mem_cons_self
        simp only [List.length_tail, hh]
        omega
      · exact htail a ha
    · exact htail a (by simpa only [routeWith, hs, ite_false] using ha)

/-- With well-sized addresses the concrete update installs precisely the
requested spent leaves and preserves every other spent quote. -/
theorem spentAt_refine (load : Address → T) (h : ℕ) (basePath : List Bool)
    (old : Option (CacheTree T Q)) (ps : List (Change Q)) (p : List Bool)
    (hp : p.length = h) (hps : ∀ ch ∈ ps, ch.1.length = h) :
    spentAt p (some (refine load h basePath old ps).1) =
      (requested p ps).or (spentAt p old) := by
  induction h generalizing basePath old ps p with
  | zero =>
    have he : p = [] := List.length_eq_zero_iff.mp hp
    subst p
    cases ps with
    | nil => cases old <;> rfl
    | cons ch ps =>
      have he' : ch.1 = [] := List.length_eq_zero_iff.mp (hps ch List.mem_cons_self)
      simp [refine, spentAt, requested, he']
  | succ h ih =>
    cases ps with
    | nil =>
      cases old with
      | none => simp [refine, requested]
      | some t => rfl
    | cons ch ps =>
      cases p with
      | nil => simp at hp
      | cons side p =>
        have hp' : p.length = h := by simpa using hp
        have hpne (q : Change Q) (hq : q ∈ ch :: ps) : q.1 ≠ [] := by
          have hs := hps q hq
          intro he
          simp [he] at hs
        cases side
        · simp only [refine, spentAt, cachedChild, Bool.false_eq_true, ite_false]
          rw [ih _ _ _ _ hp' (routeWith_length _ _ _ hps), requested_route _ _ _ hpne]
        · simp only [refine, spentAt, cachedChild, ite_true]
          rw [ih _ _ _ _ hp' (routeWith_length _ _ _ hps), requested_route _ _ _ hpne]

end CacheTree

end QuantumQueryProblems.StockTrading.Preopened
