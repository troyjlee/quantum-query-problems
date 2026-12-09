import QuantumQueryProblems.StockTrading.CacheTraversal
import QuantumQueryProblems.StockTrading.Extraction

/-!
# Compile an address agenda into exact descriptor requests
-/

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity

namespace DescriptorPlan

variable {ι σ D O A : Type}

/-- Read the finite agenda in its fixed order, passing answers to the
continuation only after all requests have been evaluated. -/
def readAgenda (read : A → (ι → σ) → D) :
    List A → (List (A × D) → DescriptorPlan ι σ D O) → DescriptorPlan ι σ D O
  | [], next => next []
  | a :: tail, next => .ask (read a) fun d =>
      readAgenda read tail (fun rest => next ((a,d) :: rest))

theorem readAgenda_trace (read : A → (ι → σ) → D) (as : List A)
    (next : List (A × D) → DescriptorPlan ι σ D O) (x : ι → σ) :
    (readAgenda read as next).trace x =
      let result := (next (as.map fun a => (a, read a x))).trace x
      (as.map (fun a => read a x) ++ result.1, result.2) := by
  induction as generalizing next with
  | nil => rfl
  | cons a as ih => simp [readAgenda, trace, ih]

variable [Fintype ι] [DecidableEq σ] [DecidableEq D]

/-- Actual descriptor-plan cost is the sum of the requested address costs,
plus a single uniform continuation bound. -/
theorem readAgenda_budget (read : A → (ι → σ) → D) (as : List A)
    (next : List (A × D) → DescriptorPlan ι σ D O)
    (cost : A → ℝ) (c : ℝ)
    (hread : ∀ a ∈ as, HasDual (read a) (cost a))
    (hn : ∀ ds, Budget (next ds) c) :
    Budget (readAgenda read as next) ((as.map cost).sum + c) := by
  induction as generalizing next with
  | nil => simpa [readAgenda] using hn []
  | cons a tail ih =>
    have ha := hread a List.mem_cons_self
    have hsub (d : D) :
        Budget (readAgenda read tail (fun rest => next ((a,d) :: rest)))
          ((tail.map cost).sum + c) :=
      ih _ (fun b hb => hread b (List.mem_cons_of_mem _ hb)) (fun rest => hn _)
    simpa [readAgenda, add_assoc] using Budget.ask ha hsub

/-- Build an adaptive run with a public number of rounds. A state that
has already stopped can use a cost-zero continuation for later rounds. -/
def rounds {S : Type} (step : S → (S → DescriptorPlan ι σ D O) → DescriptorPlan ι σ D O)
    (out : S → O) : ℕ → S → DescriptorPlan ι σ D O
  | 0, s => .done (out s)
  | j + 1, s => step s (rounds step out j)

theorem rounds_budget {S : Type}
    (step : S → (S → DescriptorPlan ι σ D O) → DescriptorPlan ι σ D O) (out : S → O)
    (g : ℝ) (stepBudget : ∀ (s : S) (next : S → DescriptorPlan ι σ D O) (c : ℝ),
      (∀ q, Budget (next q) c) → Budget (step s next) (g + c))
    (t : ℕ) (s : S) : Budget (rounds step out t s) (t * g) := by
  induction t generalizing s with
  | zero => simpa [rounds] using (Budget.done (out s))
  | succ t ih =>
    have hb := stepBudget s _ (t * g) ih
    convert hb using 1 <;> simp [rounds, Nat.cast_succ] <;> ring

end DescriptorPlan

end QuantumQueryProblems.StockTrading
