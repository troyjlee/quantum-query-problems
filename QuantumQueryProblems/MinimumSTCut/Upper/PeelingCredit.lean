import Mathlib.Data.Nat.Basic

set_option linter.style.header false

/-!
# Query credit invariant for peeling

`used` is the total degree of peeled rows, `live` is the number of already
verified incidences available at currently unpeeled vertices, and `acquired`
counts fresh records obtained by band acquisition (not by reading full rows).
The invariant holds even on failed branches when records are validated before
insertion. Connecting the physical transcript to the two transition counts is
separate from the arithmetic below.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

/-- The unspent incidences can pay for later peeling. -/
def PeelingCredit (used live acquired : ℕ) : Prop :=
  used + 3 * live ≤ 6 * acquired

theorem peelingCredit_empty : PeelingCredit 0 0 0 := by simp [PeelingCredit]

/-- An acquisition can supply at most two new live incidences per fresh record. -/
theorem peelingCredit_acquire {D P M P' m : ℕ} (h : PeelingCredit D P M)
    (hLive : P' ≤ P + 2 * m) : PeelingCredit D P' (M + m) := by
  unfold PeelingCredit at *
  omega

/-- Peeling a row removes its old live incidences and can add at most one new
live incidence at another row for each newly learned edge. -/
theorem peelingCredit_peel {D P M P' d known : ℕ} (h : PeelingCredit D P M)
    (hEligible : 2 * d ≤ 3 * known)
    (hLive : P' + 2 * known ≤ P + d) : PeelingCredit (D + d) P' M := by
  unfold PeelingCredit at *
  omega

/-- The worst-case bound is independent of the order of peeling. -/
theorem peeled_queries_le_six {D P M : ℕ} (h : PeelingCredit D P M) : D ≤ 6 * M := by
  unfold PeelingCredit at h
  omega

end QuantumQueryProblems.MinimumSTCut.Upper
