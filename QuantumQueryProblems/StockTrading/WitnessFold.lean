import QuantumQueryProblems.StockTrading.WitnessScan
import QuantumQueryProblems.StockTrading.SpentSweep

/-!
# Associative composition with witnessed keys

The raw cache can be folded in any tree shape. The lexicographic tie rules
are compatible with summing the two endpoint keys, so the merge laws retain
witnesses, not just values.
-/

namespace QuantumQueryProblems.StockTrading

variable {ι : Type} [LinearOrder ι]

@[simp] theorem addEndpoints_bot_left (b : Endpoint ι) : addEndpoints ⊥ b = ⊥ := by
  cases b <;> rfl

@[simp] theorem addEndpoints_bot_right (a : Endpoint ι) : addEndpoints a ⊥ = ⊥ := by
  cases a <;> rfl

theorem addEndpoints_mono_left (b : Endpoint ι) : Monotone (fun a => addEndpoints a b) := by
  intro a₁ a₂ h
  cases b with
  | none =>
    change addEndpoints a₁ (⊥ : Endpoint ι) ≤ addEndpoints a₂ (⊥ : Endpoint ι)
    simp
  | some y =>
    cases a₁ with
    | none =>
      change (⊥ : PairKey ι) ≤ _
      exact bot_le
    | some x₁ =>
      cases a₂ with
      | none => exact (not_le_of_gt (WithBot.bot_lt_coe x₁) h).elim
      | some x₂ =>
        have h₂ := Prod.Lex.le_iff.mp (WithBot.coe_le_coe.mp h)
        apply WithBot.coe_le_coe.mpr
        rw [Prod.Lex.le_iff]
        rcases h₂ with hl | ⟨he, hi⟩
        · exact Or.inl (by change (ofLex x₁).1 + _ < (ofLex x₂).1 + _; omega)
        · refine Or.inr ⟨congrArg (fun z : ℤ => z + (ofLex y).1) he, ?_⟩
          apply Prod.Lex.toLex_le_toLex.mpr
          rcases hi.lt_or_eq with hi' | hi'
          · exact Or.inl hi'
          · exact Or.inr ⟨hi', le_rfl⟩

theorem addEndpoints_mono_right (a : Endpoint ι) : Monotone (addEndpoints a) := by
  intro b₁ b₂ h
  cases a with
  | none =>
    change addEndpoints (⊥ : Endpoint ι) b₁ ≤ addEndpoints (⊥ : Endpoint ι) b₂
    simp
  | some x =>
    cases b₁ with
    | none =>
      change (⊥ : PairKey ι) ≤ _
      exact bot_le
    | some y₁ =>
      cases b₂ with
      | none => exact (not_le_of_gt (WithBot.bot_lt_coe y₁) h).elim
      | some y₂ =>
        have h₂ := Prod.Lex.le_iff.mp (WithBot.coe_le_coe.mp h)
        apply WithBot.coe_le_coe.mpr
        rw [Prod.Lex.le_iff]
        rcases h₂ with hl | ⟨he, hi⟩
        · exact Or.inl (by change (ofLex x).1 + (ofLex y₁).1 < _ + (ofLex y₂).1; omega)
        · exact Or.inr ⟨congrArg (fun z : ℤ => (ofLex x).1 + z) he,
            Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hi⟩)⟩

theorem addEndpoints_max_left (a b c : Endpoint ι) :
    addEndpoints (max a b) c = max (addEndpoints a c) (addEndpoints b c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (addEndpoints_mono_left c h)]
  · rw [max_eq_left h, max_eq_left (addEndpoints_mono_left c h)]

theorem addEndpoints_max_right (a b c : Endpoint ι) :
    addEndpoints a (max b c) = max (addEndpoints a b) (addEndpoints a c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (addEndpoints_mono_right a h)]
  · rw [max_eq_left h, max_eq_left (addEndpoints_mono_right a h)]

namespace WitnessScan

def empty : WitnessScan ι := ⟨true, ⊥, ⊥, ⊥⟩

structure Letter (ι : Type) where
  clear : Bool
  opening : Endpoint ι
  closing : Endpoint ι

def Letter.toScan (x : Letter ι) : WitnessScan ι := ⟨x.clear, x.opening, x.closing, ⊥⟩

@[simp] theorem empty_merge (x : WitnessScan ι) : merge empty x = x := by
  rcases x with ⟨c, s, f, v⟩
  cases c <;> simp [merge, empty]

@[simp] theorem merge_empty (x : WitnessScan ι) : merge x empty = x := by
  rcases x with ⟨c, s, f, v⟩
  cases c <;> simp [merge, empty]

theorem merge_assoc (x y z : WitnessScan ι) : merge (merge x y) z = merge x (merge y z) := by
  rcases x with ⟨xc, xs, xf, xp⟩
  rcases y with ⟨yc, ys, yf, yp⟩
  rcases z with ⟨zc, zs, zf, zp⟩
  cases xc <;> cases yc <;> cases zc <;>
    simp [merge, addEndpoints_max_left, addEndpoints_max_right, max_assoc, max_left_comm, max_comm]

def summarize (xs : List (WitnessScan ι)) : WitnessScan ι := xs.foldr merge empty

@[simp] theorem summarize_nil : summarize ([] : List (WitnessScan ι)) = empty := rfl

@[simp] theorem summarize_cons (x : WitnessScan ι) (xs : List (WitnessScan ι)) :
    summarize (x :: xs) = merge x (summarize xs) := rfl

theorem summarize_append (xs ys : List (WitnessScan ι)) :
    summarize (xs ++ ys) = merge (summarize xs) (summarize ys) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, merge_assoc]

def witnessMax {J : Type} [LinearOrder J] (xs : List (WithBot J)) : WithBot J :=
  xs.foldr max ⊥

@[simp] theorem witnessMax_nil {J : Type} [LinearOrder J] :
    witnessMax ([] : List (WithBot J)) = ⊥ := rfl

@[simp] theorem witnessMax_cons {J : Type} [LinearOrder J] (x : WithBot J)
    (xs : List (WithBot J)) :
    witnessMax (x :: xs) = max x (witnessMax xs) := rfl

theorem witnessMax_append {J : Type} [LinearOrder J] (xs ys : List (WithBot J)) :
    witnessMax (xs ++ ys) = max (witnessMax xs) (witnessMax ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, max_assoc]

theorem witnessMax_addEndpoints (a : Endpoint ι) (xs : List (Endpoint ι)) :
    witnessMax (xs.map (addEndpoints a)) = addEndpoints a (witnessMax xs) := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp [ih, addEndpoints_max_right]

/-- Enumerate suffix closers reachable before the first barrier. -/
def closingKeys : List (Letter ι) → List (Endpoint ι)
  | [] => []
  | x :: xs => x.closing :: if x.clear then closingKeys xs else []

/-- The complete ordered-pair witness list, with a bottom candidate for
any unusable endpoint. -/
def pairKeys : List (Letter ι) → List (PairKey ι)
  | [] => []
  | x :: xs => pairKeys xs ++ (closingKeys xs).map (addEndpoints x.opening)

theorem summarize_finish_key (xs : List (Letter ι)) :
    (summarize (xs.map Letter.toScan)).finish = witnessMax (closingKeys xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.clear <;> simp [Letter.toScan, merge, closingKeys, h, ih]

theorem summarize_pair_key (xs : List (Letter ι)) :
    (summarize (xs.map Letter.toScan)).pair = witnessMax (pairKeys xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Letter.toScan, merge, pairKeys, witnessMax_append, witnessMax_addEndpoints,
      summarize_finish_key, ih]

theorem witnessMax_attained {J : Type} [LinearOrder J] (xs : List (WithBot J)) :
    witnessMax xs = ⊥ ∨ witnessMax xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [witnessMax_cons]
    rcases le_total x (witnessMax xs) with h | h
    · rw [max_eq_right h]
      exact ih.imp_right (List.mem_cons_of_mem x)
    · exact Or.inr (by rw [max_eq_left h]; exact List.mem_cons_self)

theorem le_witnessMax_of_mem {J : Type} [LinearOrder J] (xs : List (WithBot J))
    {x : WithBot J} (hx : x ∈ xs) : x ≤ witnessMax xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- Reachable closers are exactly those with a clear list before them. -/
theorem mem_closingKeys {xs : List (Letter ι)} {k : Endpoint ι} :
    k ∈ closingKeys xs ↔ ∃ pre x post, xs = pre ++ x :: post ∧
      pre.all Letter.clear = true ∧ k = x.closing := by
  induction xs with
  | nil => simp [closingKeys]
  | cons a xs ih =>
    constructor
    · intro h
      simp only [closingKeys, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨[], a, xs, rfl, rfl, rfl⟩
      · by_cases hc : a.clear = true
        · have h' : k ∈ closingKeys xs := by simpa only [hc, ite_true] using h
          obtain ⟨pre, x, post, hxs, hpre, hk⟩ := ih.mp h'
          exact ⟨a :: pre, x, post, by simp [hxs], by simp [hc, hpre], hk⟩
        · simp [hc] at h
    · rintro ⟨pre, x, post, hxs, hc, hk⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hxs
        simp [closingKeys, hk, hxs.1]
      | cons b pre =>
        simp only [List.cons_append, List.cons.injEq] at hxs
        have hp : b.clear = true ∧ pre.all Letter.clear = true := by simpa using hc
        have hn := ih.mpr ⟨pre, x, post, hxs.2, hp.2, hk⟩
        have hclear : a.clear = true := hxs.1 ▸ hp.1
        simp [closingKeys, hclear, hn]

/-- The flattened summary's witness candidates are exactly the ordered
pairs whose intervening positions can all be crossed. -/
theorem mem_pairKeys {xs : List (Letter ι)} {k : PairKey ι} :
    k ∈ pairKeys xs ↔ ∃ pre x middle y post, xs = pre ++ (x :: (middle ++ y :: post)) ∧
      middle.all Letter.clear = true ∧ k = addEndpoints x.opening y.closing := by
  induction xs with
  | nil => simp [pairKeys]
  | cons a xs ih =>
    constructor
    · intro h
      simp only [pairKeys, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨c, hc, hck⟩
      · obtain ⟨pre, x, middle, y, post, hxs, hmiddle, hk⟩ := ih.mp h
        exact ⟨a :: pre, x, middle, y, post, by simp [hxs], hmiddle, hk⟩
      · obtain ⟨middle, y, post, hxs, hmiddle, he⟩ := mem_closingKeys.mp hc
        exact ⟨[], a, middle, y, post, by simp [hxs], hmiddle, by rw [← hck, he]⟩
    · rintro ⟨pre, x, middle, y, post, hxs, hmiddle, hk⟩
      simp only [pairKeys, List.mem_append, List.mem_map]
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hxs
        right
        refine ⟨y.closing, mem_closingKeys.mpr ⟨middle, y, post, hxs.2, hmiddle, rfl⟩, ?_⟩
        rw [hxs.1, hk]
      | cons b pre =>
        simp only [List.cons_append, List.cons.injEq] at hxs
        exact Or.inl (ih.mpr ⟨pre, x, middle, y, post, hxs.2, hmiddle, hk⟩)

theorem offsetKey_order (c : ℤ) : Monotone (offsetKey (α := ι) c) := by
  intro a b hab
  cases a
  · exact bot_le
  next x =>
    cases b
    · exact (not_le_of_gt (WithBot.bot_lt_coe x) hab).elim
    next y =>
      have ho := Prod.Lex.le_iff.mp (WithBot.coe_le_coe.mp hab)
      apply WithBot.coe_le_coe.mpr
      rcases ho with h | ⟨he, hi⟩
      · exact Prod.Lex.le_iff.mpr <| Or.inl (by change (ofLex x).1 + c < (ofLex y).1 + c; omega)
      · exact Prod.Lex.le_iff.mpr <| Or.inr ⟨congrArg (fun z : ℤ => z + c) he, hi⟩

theorem offsetKey_max (c : ℤ) (a b : Endpoint ι) :
    offsetKey c (max a b) = max (offsetKey c a) (offsetKey c b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (offsetKey_order c h)]
  · rw [max_eq_left h, max_eq_left (offsetKey_order c h)]

theorem addEndpoints_offset (c : ℤ) (a b : Endpoint ι) :
    addEndpoints (offsetKey (-c) a) (offsetKey c b) = addEndpoints a b := by
  cases a
  · rfl
  next x =>
    cases b
    · rfl
    next y =>
      have hs : ((ofLex x).1 + -c) + ((ofLex y).1 + c) =
          (ofLex x).1 + (ofLex y).1 := by ring
      change (↑(toLex (((ofLex x).1 + -c) + ((ofLex y).1 + c),
        toLex ((ofLex x).2, (ofLex y).2))) : PairKey ι) = _
      rw [hs]
      rfl

@[simp] theorem offsetKey_bot (c : ℤ) :
    offsetKey c (⊥ : Endpoint ι) = ⊥ := rfl

theorem shift_merge_witness (c : ℤ) (l r : WitnessScan ι) :
    shift c (merge l r) = merge (shift c l) (shift c r) := by
  rcases l with ⟨lc, ls, lf, lp⟩
  rcases r with ⟨rc, rs, rf, rp⟩
  cases lc <;> cases rc <;> simp [shift, merge, offsetKey_max, addEndpoints_offset]

def Letter.shift (c : ℤ) (x : Letter ι) : Letter ι :=
  ⟨x.clear, offsetKey (-c) x.opening, offsetKey c x.closing⟩

theorem summarize_shift_witness (c : ℤ) (xs : List (Letter ι)) :
    summarize ((xs.map (Letter.shift c)).map Letter.toScan) =
      shift c (summarize (xs.map Letter.toScan)) := by
  induction xs with
  | nil => simp [shift, empty, offsetKey]
  | cons x xs ih =>
    simp only [List.map_cons, summarize_cons, ih, shift_merge_witness]
    rfl

end WitnessScan

end QuantumQueryProblems.StockTrading
