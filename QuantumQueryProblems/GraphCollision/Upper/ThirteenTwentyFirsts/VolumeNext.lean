import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VolumeStep
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.AfterFirst

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Transferring promises between dense rounds

Negative volume is measured on the surviving marks. The original
neighborhood and row caps persist under arbitrary graph deletions on a
negative input. On a positive input we need the next call only if it still
contains an active collision.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace Bucket

def relevant (G H : SimpleGraph V) (f : Filter V) (x : V → Bool) :=
  ¬HasCollision G x ∨ HasCollision H (f x)

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma transfer (le : H ≤ G) (hf : Valid F' B U)
    (hx : LocalInput G A B k P m s q t x) (hg : relevant G H F' x) :
    LocalInput H A B k P m s q t x := by
  classical
  have hneg (hn : ¬HasCollision H x) : ¬HasCollision G x :=
    hg.resolve_right (fun hc => hn (hf.collision hc))
  refine ⟨⟨hx.1.1.mono le (Subset.refl _) (Subset.refl _), fun hn => ?_⟩,hx.2.1,fun hn u => ?_⟩
  · obtain ⟨ha,hb,h₁,h₂⟩ := hx.1.2 (hneg hn)
    exact ⟨ha,hb,(volume_mono le A x).trans h₁,(volume_mono le B x).trans h₂⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hx.2.2 (hneg hn) u)
  intro w hw
  exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
    (le ((H.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)),(mem_inter.mp hw).2⟩

lemma halve (hp : 128 ≤ P) {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    P * (2 * (w * 2 * t ^ 2 / P ^ 6)) ≤ w * t ^ 2 := by
  have hp' : 0 < P := by linarith
  have h1 : 1 ≤ P := by linarith
  have he : 4 ≤ P ^ 5 := (by linarith : 4 ≤ P).trans (le_self_pow₀ h1 (by decide))
  calc
    _ = (4 / P ^ 5) * (w * t ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr he)

lemma transfer_pre (le : H ≤ G) (hf : Valid F' B U) (hp : 128 ≤ P)
    (hx : LocalInput G A B k P m s q t x) (hg : relevant G H F' x)
    (hw : 0 ≤ v) (hm : ¬HasCollision G x →
      volume H A (F' x) ≤ P * (2 * (v * 2 * t ^ 2 / P ^ 6))) :
    Pre H A B k P m s q t F' v x := by
  refine ⟨transfer le hf hx hg,fun hn => ?_⟩
  have hn' := hg.resolve_right (fun hc => hn (hf.collision hc))
  exact (hm hn').trans (halve hp hw t)

def Done (G : SimpleGraph V) (A : Finset V) (F : Filter V) (P c : ℝ)
    (x : V → Bool) : Option (Finset V) → Prop
  | none => HasCollision G x
  | some S => S ⊆ A ∧ (S.card : ℝ) ≤ c * (A.card / P ^ 410) ∧
      (HasCollision G (F x) → Incident G S x)

open Classical in
def validate (A : Finset V) (P c : ℝ) : Option (Finset V) → Option (Finset V)
  | none => none
  | some S => if S ⊆ A ∧ (S.card : ℝ) ≤ c * (A.card / P ^ 410) then some S else none

def addRows (S : Finset V) (out : Option (Finset V)) := out.map (S ∪ ·)

open Classical in
lemma continue_done {S : Finset V} {c : ℝ} (le : H ≤ G)
    (hs : S ⊆ A) (hc : (S.card : ℝ) ≤ P * (A.card / P ^ 410))
    (hsurv : HasCollision G (F x) → Incident G S x ∨ (1 < v ∧ HasCollision H (F' x)))
    {out : Option (Finset V)}
    (ho : relevant G H F' x → Done H A F' P c x out) :
    Done G A F P (P + c) x (addRows S (validate A P c out)) := by
  rcases out with _|T
  · change HasCollision G x
    by_contra hn
    exact hn (HasCollision.mono le (ho (.inl hn)))
  rw [validate]
  split
  next ok =>
    refine ⟨union_subset hs ok.1,?_,fun hg => ?_⟩
    · rw [add_mul]
      exact (show ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) by
        exact_mod_cast card_union_le S T).trans (add_le_add hc ok.2)
    rcases hsurv hg with hi|⟨_,ha⟩
    · exact hi.mono le_rfl subset_union_left
    exact ((ho (.inr ha)).2.2 ha).mono le subset_union_right
  next bad =>
    change HasCollision G x
    by_contra hn
    exact bad ⟨(ho (.inl hn)).1,(ho (.inl hn)).2.1⟩

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
