import QuantumQueryProblems.MinimumSTCut.Upper.BankUpdate

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! A finite state representation for the exact bank, separate from rational
graph semantics. Arbitrary invalid states still decode to loopless nonnegative graphs. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open MinimumCut

/-- One optional finite letter for each undirected pair. -/
abbrev CodedBank (V C : Type) := Sym2 V → Option C

namespace CodedBank

variable {V C : Type} [DecidableEq V]

def empty : CodedBank V C := fun _ => none

def merge (B delta : CodedBank V C) : CodedBank V C :=
  fun e => (B e).orElse (fun _ => delta e)

/-- Decode malformed entries safely, dropping loops. Valid entries keep their
exact weights. -/
def decode (dec : C → ℚ) (B : CodedBank V C) : EdgeBank V where
  record e := if e.IsDiag then none else (B e).map (fun c => max 0 (dec c))
  nonneg u v := by
    by_cases he : s(u, v).IsDiag
    · simp [he]
    · cases h : B s(u, v)
      · simp [he, h]
      · simp [he, h, le_max_left]
  loopless v := by simp [Sym2.mk_isDiag_iff]

theorem decode_merge (dec : C → ℚ) (B delta : CodedBank V C) :
    (merge B delta).decode dec = mergeBank (B.decode dec) (delta.decode dec) := by
  have h : Function.Injective (@EdgeBank.record V) := by
    intro a b hab
    cases a
    cases b
    congr
  apply h
  funext e
  change (if e.IsDiag then none else (merge B delta e).map _) =
    (if e.IsDiag then none else (B e).map _).orElse
      (fun _ => if e.IsDiag then none else (delta e).map _)
  by_cases he : e.IsDiag
  · simp [he]
  · cases hb : B e <;> simp [merge, he, hb]

/-- A valid non-loop coded record agrees with the actual graph. This invariant
does not require any theorem about arbitrary invalid oracle transcripts. -/
def ExactFor (B : CodedBank V C) (dec : C → ℚ) (G : WGraph V) : Prop :=
  ∀ e c, B e = some c → G.wPair e = dec c

theorem exactFor_merge {dec : C → ℚ} {G : WGraph V} {B delta : CodedBank V C}
    (hB : B.ExactFor dec G) (hD : delta.ExactFor dec G) :
    (merge B delta).ExactFor dec G := by
  intro e c he
  unfold merge at he
  cases h : B e with
  | none => exact hD e c (by simpa [h] using he)
  | some a =>
    have hac : a = c := by simpa [h] using he
    exact (hB e a h).trans (congrArg dec hac)

theorem decode_exact {dec : C → ℚ} {G : WGraph V} {B : CodedBank V C}
    (hB : B.ExactFor dec G) : (B.decode dec).ExactFor G := by
  intro e q hq
  change (if e.IsDiag then none else (B e).map (fun c => max 0 (dec c))) = some q at hq
  split at hq
  · simp at hq
  · cases h : B e with
    | none => simp [h] at hq
    | some c =>
      have hc : G.wPair e = dec c := hB e c h
      have hp : 0 ≤ G.wPair e := by
        induction e using Sym2.ind with
        | _ u v => exact G.nonneg u v
      have hEq : max 0 (dec c) = q := by simpa [h] using hq
      rw [hc, ← hEq, max_eq_right (hc ▸ hp)]

theorem decode_contains {dec : C → ℚ} {B : CodedBank V C} {e : Sym2 V} {c : C}
    (he : ¬ e.IsDiag) (hc : B e = some c) :
    (B.decode dec).record e = some (max 0 (dec c)) := by
  simp [decode, he, hc]

end CodedBank

end QuantumQueryProblems.MinimumSTCut.Upper
