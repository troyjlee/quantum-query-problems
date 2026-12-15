import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Parameters

set_option linter.style.header false

/-!
# A single column-codegree split for both variance terms

At the threshold L = h²/(θ² M) the two interpolation inequalities
control B/L² and B/L³ directly. A fraction A/(A+B/L²) of the large-pair
term will be summed over the whole graph.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

/-- Scales needed by the deterministic second moment analysis. -/
structure Bounds (θ M H A B h : ℝ) : Prop where
  θ_pos : 0 < θ
  M_pos : 0 < M
  H_pos : 0 < H
  A_pos : 0 < A
  B_pos : 0 < B
  h_pos : 0 < h
  H_le : H ≤ θ
  hm : θ ^ 2 * H * M ≤ h ^ 2
  a : θ * A ≤ h
  mb : θ ^ 5 * M ^ 2 * B ≤ h ^ 5
  mb' : θ ^ 8 * M ^ 3 * B ≤ h ^ 7

def split (θ M h : ℝ) := h ^ 2 / (θ ^ 2 * M)
def share (A B L : ℝ) := A / (A + B / L ^ 2)

variable {θ M H A B h d D C s e : ℝ}

theorem from_cubic (hc : Cubic d D C s θ e h)
    (hD : 0 < D) (hC : 0 < C) (hs : 0 < s) (hθ : 0 < θ)
    (he : 0 < e) (hH : s ^ 2 * D ≤ θ) :
    Bounds θ (e ^ 2 / θ) (s ^ 2 * D) (D * C) (D ^ 2 * s ^ 2 * C ^ 3) h :=
  ⟨hθ,by positivity,by positivity,by positivity,by positivity,hc.pos,hH,
    hc.hm,by rw [← mul_assoc]; exact hc.a,hc.mb,hc.mb'⟩

theorem split_ge (hc : Cubic d D C s θ e h) (hθ : 0 < θ) (he : 0 < e) :
    C ≤ split θ (e ^ 2 / θ) h := by
  unfold split
  rw [le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring : C * (θ ^ 2 * (e ^ 2 / θ)) = θ ^ 2 * C * (e ^ 2 / θ))).trans hc.cm

theorem share_mul {L : ℝ} (ha : 0 < A) (hb : 0 < B) :
    share A B L * (A + B / L ^ 2) = A := by
  unfold share
  exact div_mul_cancel₀ _ (by positivity)

theorem share_nonneg {L : ℝ} (ha : 0 < A) (hb : 0 < B) : 0 ≤ share A B L := by
  unfold share
  positivity

theorem share_le {L : ℝ} (ha : 0 < A) (hb : 0 < B) : share A B L ≤ 1 := by
  unfold share
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

namespace Bounds

variable (hB : Bounds θ M H A B h)
include hB

theorem split_pos : 0 < split θ M h := by
  obtain ⟨hθ,hM,_,_,_,hh,_⟩ := hB
  unfold split
  positivity

theorem split_eq : θ ^ 2 * (split θ M h * M) = h ^ 2 := by
  obtain ⟨hθ,hM,_⟩ := hB
  unfold split
  field_simp

theorem row : θ * (A + B / split θ M h ^ 2) ≤ 2 * h := by
  have h₁ := hB.a
  obtain ⟨hθ,hM,_,_,_,hh,_,_,_,h₂,_⟩ := hB
  have hb : θ * (B / split θ M h ^ 2) ≤ h := by
    unfold split
    field_simp
    linarith only [h₂]
  rw [mul_add]
  linarith only [h₁,hb]

theorem partners : θ ^ 2 * (B / split θ M h ^ 3) ≤ h := by
  obtain ⟨hθ,hM,_,_,_,hh,_,_,_,_,h₃⟩ := hB
  unfold split
  field_simp
  linarith only [h₃]

theorem local_part {P R U : ℝ} (hp : 0 ≤ P) (hu : 0 ≤ U)
    (hR : split θ M h * R ≤ P * (A + B / split θ M h ^ 2) * U) :
    θ ^ 2 * R ≤ θ ^ 2 * share A B (split θ M h) * R + P * h * U := by
  let L := split θ M h
  have hl : 0 < L := hB.split_pos
  have hs := share_mul (L := L) hB.A_pos hB.B_pos
  have hs' : 0 ≤ 1 - share A B L := sub_nonneg.mpr (share_le hB.A_pos hB.B_pos)
  have ht : 0 < θ := hB.θ_pos
  have hrem : (1 - share A B L) * (A + B / L ^ 2) = B / L ^ 2 := by
    rw [sub_mul,hs]
    ring
  suffices θ ^ 2 * (1 - share A B L) * R ≤ P * h * U by
    unfold L at this
    linarith only [this]
  calc
    _ = (θ ^ 2 * (1 - share A B L) / L) * (L * R) := by field_simp
    _ ≤ (θ ^ 2 * (1 - share A B L) / L) * (P * (A + B / L ^ 2) * U) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = P * (θ ^ 2 * (B / L ^ 3)) * U := by
      rw [show B / L ^ 3 = (1 - share A B L) * (A + B / L ^ 2) / L by rw [hrem]; ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB.partners hp) hu

theorem low_pair : θ * H ^ 2 * M ≤ h ^ 2 := by
  have hH := hB.H_pos
  have hθ := hB.θ_pos
  have hM := hB.M_pos
  calc
    _ = θ * H * H * M := by ring
    _ ≤ θ * θ * H * M := by gcongr; exact hB.H_le
    _ = θ ^ 2 * H * M := by ring
    _ ≤ _ := hB.hm

end Bounds

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
