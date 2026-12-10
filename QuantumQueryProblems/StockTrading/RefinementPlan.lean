import QuantumQueryProblems.StockTrading.AgendaPlan

/-!
# Compile and charge a concrete cache refinement
-/

namespace QuantumQueryProblems.StockTrading.Preopened.CacheTree

open QuantumQueryComplexity

variable {ι σ T Q O : Type}

def recorded (fallback : T) (replies : List (Address × T)) (a : Address) : T :=
  ((replies.find? fun ch => decide (ch.1 = a)).map Prod.snd).getD fallback

theorem recorded_of_mem (fallback : T) (as : List Address) (load : Address → T) {a : Address}
    (ha : a ∈ as) :
    recorded fallback (as.map fun b => (b, load b)) a = load a := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases he : b = a
    · subst b
      simp [recorded]
    · have hmem := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      simpa [recorded, he] using ih hmem

/-- Replay the refinement after reading its finite, shape-dependent agenda. -/
def refinementPlan (fallback : T) (read : Address → (ι → σ) → T)
    (h : ℕ) (basePath : List Bool) (old : Option (CacheTree T Q)) (ps : List (Change Q))
    (next : CacheTree T Q → DescriptorPlan ι σ T O) : DescriptorPlan ι σ T O :=
  DescriptorPlan.readAgenda read (agenda h basePath old ps) fun replies =>
    next (refine (recorded fallback replies) h basePath old ps).1

/-- The replay gives exactly the same updated cache as the reference
refinement with direct access to all raw summaries. -/
theorem refinementPlan_trace (fallback : T) (read : Address → (ι → σ) → T)
    (h : ℕ) (basePath : List Bool) (old : Option (CacheTree T Q)) (ps : List (Change Q))
    (next : CacheTree T Q → DescriptorPlan ι σ T O) (x : ι → σ) :
    (refinementPlan fallback read h basePath old ps next).trace x =
      let result := (next (refine (fun a => read a x) h basePath old ps).1).trace x
      ((agenda h basePath old ps).map (fun a => read a x) ++ result.1, result.2) := by
  unfold refinementPlan
  rw [DescriptorPlan.readAgenda_trace]
  have he := refine_congr (T := T) (Q := Q)
    (load := recorded fallback ((agenda h basePath old ps).map fun a => (a, read a x)))
    (load' := fun a => read a x)
    h basePath old ps (fun a ha => recorded_of_mem _ _ _ ha)
  rw [he]

variable [Fintype ι] [DecidableEq σ] [DecidableEq T]

/-- Charge a concrete refinement at its syntactic query bound. This caps
all possible descriptor answers, not just the successful ones. -/
theorem refinementPlan_budget (fallback : T) (read : Address → (ι → σ) → T)
    (h : ℕ) (basePath : List Bool) (old : Option (CacheTree T Q)) (ps : List (Change Q))
    (next : CacheTree T Q → DescriptorPlan ι σ T O) (q : ℕ → ℝ) (c G : ℝ)
    (hp : ps ≠ []) (hlen : ps.length ≤ 2) (hG : 0 ≤ G)
    (hq : ∀ k, q k ≤ G * Real.sqrt 2 ^ k)
    (hread : ∀ a ∈ agenda h basePath old ps, HasDual (read a) (q a.2))
    (hn : ∀ t, DescriptorPlan.Budget (next t) c) :
    DescriptorPlan.Budget (refinementPlan fallback read h basePath old ps next)
      (6 * G * Real.sqrt 2 ^ h + c) := by
  have hb := DescriptorPlan.readAgenda_budget read (agenda h basePath old ps)
    (fun replies => next (refine (recorded fallback replies) h basePath old ps).1)
    (fun a => q a.2) c hread (fun _ => hn _)
  apply DescriptorPlan.Budget.mono hb
  have he : (agenda h basePath old ps).map Prod.snd =
      rawCalls h (old.map shape) (ps.map Prod.fst) := by
    rw [← refine_agenda (fun _ => fallback), refine_heights]
  have hp' : ps.map Prod.fst ≠ [] := by cases ps <;> simp_all
  have hlen' : (ps.map Prod.fst).length ≤ 2 := by simpa using hlen
  have hcost := two_endpoint_cost h (old.map shape) (ps.map Prod.fst) hp' hlen' q G hG hq
  change ((agenda h basePath old ps).map (q ∘ Prod.snd)).sum + c ≤ _
  rw [← List.map_map, he]
  exact add_le_add_left hcost c

end QuantumQueryProblems.StockTrading.Preopened.CacheTree
