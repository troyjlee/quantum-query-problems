import QuantumQueryProblems.FourCycle.Lower.Interactions
import QuantumQueryComplexity.Quantum.JointState.Restrict

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Vertex masks and the Walsh transform

The combinatorial and Fourier-analytic part of milestone 6 of the plan (turning a promised
decider into a finder).

* **The promise.** `presentRects x` is the set of rectangles present in `x`; it is in bijection
  with the four-cycles of `bipGraph x` (`card_presentRects`). `hasRect x` is the decision
  (`hasRect_eq_true_iff`: a four-cycle exists), and `Promised n` is the subtype of inputs with at
  most one rectangle.
* **Masks.** A mask `s : Vert n → Bool` keeps the vertices `w` with `s w = true`. The masked input
  `maskIn s x` keeps the edges of `x` whose two endpoints are kept; erased vertices stay in the
  vertex set as isolated vertices. `maskIdx s` sends a surviving query index to itself and an
  erased edge to `none`, so the library's padded read of `x` along `maskIdx s` is `maskIn s x`
  (`padRead_maskIdx`). Masking keeps the promise (`card_presentRects_maskIn_le`), and if `C` is the
  only rectangle of `x`, the correct decision on mask `s` is `a_S(s) = ∏_{v ∈ S} s_v` with
  `S = V(C)` (`hasRect_maskIn`).
* **Decoding.** `rectMask C` is the indicator `1_S` of the four vertices of `C`, and `decode u`
  reads a mask with exactly two kept rows and two kept columns as that rectangle
  (`decode_rectMask`).
* **The Walsh transform** on the masks: `walsh u s = (−1)^{⟨u, s⟩}/√M` with `M = 2^{2n}` the
  number of masks (`walshSign`, `walsh`). It is unitary (`walsh_mem_unitaryGroup`, from the
  orthogonality of the characters, `sum_walshSign_mul`). Its coefficient at `1_S` of the uniform
  superposition signed by the answers is
  `∑_s walsh(1_S, s) · M^{-1/2} (−1)^{a_S(s)} = −1/8` (`walshCoeff_rectMask`): the parity of the
  four bits of `S` has mean zero and changes sign only on the all-ones setting, and the remaining
  coordinates factor out.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset
open scoped Matrix

variable {n : ℕ}

/-! ## The promise and the decision -/

/-- **The rectangles present in `x`.** -/
def presentRects (x : Fin n × Fin n → Bool) : Finset (Rect (Fin n) (Fin n)) :=
  univ.filter fun C => C.Present x

/-- They correspond to the four-cycles of `bipGraph x`. -/
theorem card_presentRects (x : Fin n × Fin n → Bool) :
    #(presentRects x) = #(fourCycles (bipGraph x)) :=
  (card_fourCycles_bipGraph x).symm

/-- **The decision**: some rectangle is present in `x`. -/
def hasRect (x : Fin n × Fin n → Bool) : Bool := decide (∃ C : Rect (Fin n) (Fin n), C.Present x)

/-- The decision is "`bipGraph x` contains a four-cycle". -/
theorem hasRect_eq_true_iff (x : Fin n × Fin n → Bool) :
    hasRect x = true ↔ HasFourCycle (bipGraph x) := by
  rw [hasRect, decide_eq_true_iff, hasFourCycle_bipGraph_iff]

/-- **The promised inputs**: at most one rectangle (at most one four-cycle) is present. -/
abbrev Promised (n : ℕ) : Type := {x : Fin n × Fin n → Bool // #(presentRects x) ≤ 1}

/-! ## Masks -/

/-- **A vertex mask**: the vertices `w` with `s w = true` are kept. -/
abbrev Mask (n : ℕ) : Type := Vert n → Bool

/-- **The masked input**: an edge survives when it is present in `x` and both of its endpoints
are kept. Erased vertices stay in the vertex set, isolated. -/
def maskIn (s : Mask n) (x : Fin n × Fin n → Bool) : Fin n × Fin n → Bool :=
  fun e => x e && (s (.inl e.1) && s (.inr e.2))

/-- **The index restriction of a mask**: a query index whose two endpoints are kept is sent to
itself, an erased edge to `none` (a known zero). -/
def maskIdx (s : Mask n) : Fin n × Fin n → Option (Fin n × Fin n) :=
  fun e => if (s (.inl e.1) && s (.inr e.2)) = true then some e else none

/-- The library's padded read along `maskIdx s` is the masked input. -/
theorem padRead_maskIdx (s : Mask n) (x : Fin n × Fin n → Bool) :
    padRead (maskIdx s) x = maskIn s x := by
  funext e
  by_cases h : (s (.inl e.1) && s (.inr e.2)) = true
  · have hφ : maskIdx s e = some e := by simp only [maskIdx, h, ite_true]
    simp only [padRead, hφ, maskIn, h, Bool.and_true]
  · have hφ : maskIdx s e = none := by simp [maskIdx, h]
    simp only [padRead, hφ, maskIn, Bool.eq_false_iff.mpr h, Bool.and_false]

theorem inl_mem_rectVerts {C : Rect (Fin n) (Fin n)} {a : Fin n} :
    (.inl a : Vert n) ∈ rectVerts C ↔ a ∈ C.rows := by
  simp [rectVerts]

theorem inr_mem_rectVerts {C : Rect (Fin n) (Fin n)} {b : Fin n} :
    (.inr b : Vert n) ∈ rectVerts C ↔ b ∈ C.cols := by
  simp [rectVerts]

/-- A rectangle is present in the masked input exactly when it is present in `x` and its four
vertices are kept. -/
theorem present_maskIn_iff {C : Rect (Fin n) (Fin n)} {s : Mask n} {x : Fin n × Fin n → Bool} :
    C.Present (maskIn s x) ↔ C.Present x ∧ ∀ v ∈ rectVerts C, s v = true := by
  constructor
  · intro h
    have hx : ∀ e ∈ C.edges, x e = true ∧ s (.inl e.1) = true ∧ s (.inr e.2) = true :=
      fun e he => by simpa only [maskIn, Bool.and_eq_true] using h e he
    refine ⟨fun e he => (hx e he).1, ?_⟩
    rintro (a | b) hv
    · obtain ⟨b, hb⟩ := C.cols_nonempty
      exact (hx (a, b) (Rect.mem_edges.mpr ⟨inl_mem_rectVerts.mp hv, hb⟩)).2.1
    · obtain ⟨a, ha⟩ := C.rows_nonempty
      exact (hx (a, b) (Rect.mem_edges.mpr ⟨ha, inr_mem_rectVerts.mp hv⟩)).2.2
  · rintro ⟨hx, hs⟩ e he
    have he' := Rect.mem_edges.mp he
    simp only [maskIn, hx e he, hs _ (inl_mem_rectVerts.mpr he'.1),
      hs _ (inr_mem_rectVerts.mpr he'.2), Bool.and_self]

/-- **Masking keeps the promise**: the masked input has no more rectangles than `x`. -/
theorem card_presentRects_maskIn_le (s : Mask n) (x : Fin n × Fin n → Bool) :
    #(presentRects (maskIn s x)) ≤ #(presentRects x) :=
  card_le_card fun C hC => by
    simp only [presentRects, mem_filter, mem_univ, true_and] at hC ⊢
    exact (present_maskIn_iff.mp hC).1

/-- **The answer on a masked input.** If `C` is the only rectangle present in `x`, the masked
input has a rectangle exactly when the four vertices `S = V(C)` are kept: the correct decision is
`a_S(s) = ∏_{v ∈ S} s_v`. -/
theorem hasRect_maskIn {x : Fin n × Fin n → Bool} {C : Rect (Fin n) (Fin n)}
    (hC : ∀ C', C'.Present x ↔ C' = C) (s : Mask n) :
    hasRect (maskIn s x) = decide (∀ v ∈ rectVerts C, s v = true) := by
  rw [hasRect]
  refine decide_eq_decide.mpr ⟨?_, fun hs => ⟨C, present_maskIn_iff.mpr ⟨(hC C).mpr rfl, hs⟩⟩⟩
  rintro ⟨C', hC'⟩
  obtain ⟨hx, hs⟩ := present_maskIn_iff.mp hC'
  rwa [(hC C').mp hx] at hs

/-! ## Decoding a mask -/

/-- **The mask `1_S`** keeping exactly the four vertices of `C`. -/
def rectMask (C : Rect (Fin n) (Fin n)) : Mask n := fun v => decide (v ∈ rectVerts C)

/-- **Decoding a mask** into a rectangle: the kept rows and the kept columns, when there are
exactly two of each; `none` otherwise. -/
def decode (u : Mask n) : Option (Rect (Fin n) (Fin n)) :=
  if h : #(univ.filter fun a => u (.inl a) = true) = 2 ∧
      #(univ.filter fun b => u (.inr b) = true) = 2 then
    some (⟨_, h.1⟩, ⟨_, h.2⟩)
  else none

/-- `1_S` decodes to `C`. -/
theorem decode_rectMask (C : Rect (Fin n) (Fin n)) : decode (rectMask C) = some C := by
  have hr : (univ.filter fun a => rectMask C (.inl a) = true) = C.rows := by
    ext a
    simp [rectMask, inl_mem_rectVerts]
  have hc : (univ.filter fun b => rectMask C (.inr b) = true) = C.cols := by
    ext b
    simp [rectMask, inr_mem_rectVerts]
  have h : #(univ.filter fun a => rectMask C (.inl a) = true) = 2 ∧
      #(univ.filter fun b => rectMask C (.inr b) = true) = 2 :=
    ⟨by rw [hr]; exact C.1.2, by rw [hc]; exact C.2.2⟩
  unfold decode
  split
  · exact congrArg some (Prod.ext (Subtype.ext hr) (Subtype.ext hc))
  · contradiction

/-! ## The Walsh transform on masks -/

/-- **The Walsh sign** `(−1)^{⟨u, s⟩}`. -/
def walshSign (u s : Mask n) : ℝ := ∏ v, if (u v && s v) = true then -1 else 1

theorem walshSign_comm (u s : Mask n) : walshSign u s = walshSign s u := by
  simp only [walshSign, Bool.and_comm]

theorem card_mask : Fintype.card (Mask n) = 2 ^ Fintype.card (Vert n) := by
  rw [Fintype.card_fun, Fintype.card_bool]

/-- **Orthogonality of the Walsh characters**:
`∑_s (−1)^{⟨u, s⟩} (−1)^{⟨u', s⟩} = M [u = u']`. -/
theorem sum_walshSign_mul (u u' : Mask n) :
    ∑ s, walshSign u s * walshSign u' s = if u = u' then (Fintype.card (Mask n) : ℝ) else 0 := by
  have h : ∀ s : Mask n, walshSign u s * walshSign u' s
      = ∏ v, ((if (u v && s v) = true then (-1 : ℝ) else 1) *
          (if (u' v && s v) = true then -1 else 1)) := fun s => by
    rw [walshSign, walshSign, ← prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun v (b : Bool) => (if (u v && b) = true then (-1 : ℝ) else 1) *
    (if (u' v && b) = true then -1 else 1))]
  have h2 : ∀ v, (∑ b : Bool, (if (u v && b) = true then (-1 : ℝ) else 1) *
      (if (u' v && b) = true then -1 else 1)) = if u v = u' v then 2 else 0 := by
    intro v
    cases u v <;> cases u' v <;> norm_num [Fintype.sum_bool]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero, card_mask, prod_const, card_univ]
  by_cases huu : u = u'
  · simp [huu]
  · have : ¬ ∀ v, u v = u' v := fun hv => huu (funext hv)
    simp only [this, huu, ite_false]

/-- The normalization `M^{-1/2}`, the amplitude of each mask in the uniform superposition. -/
noncomputable def maskAmp (n : ℕ) : ℝ := (Real.sqrt (Fintype.card (Mask n)))⁻¹

private lemma card_mask_pos : (0 : ℝ) < Fintype.card (Mask n) := by
  exact_mod_cast Fintype.card_pos

private lemma maskAmp_sq : maskAmp n * maskAmp n = (Fintype.card (Mask n) : ℝ)⁻¹ := by
  rw [maskAmp, ← mul_inv, Real.mul_self_sqrt card_mask_pos.le]

/-- `M · M^{-1} = 1`: the uniform superposition is a unit vector. -/
theorem card_mul_maskAmp_sq : (Fintype.card (Mask n) : ℝ) * (maskAmp n * maskAmp n) = 1 := by
  rw [maskAmp_sq, mul_inv_cancel₀ card_mask_pos.ne']

/-- **The Walsh transform** `walsh u s = (−1)^{⟨u, s⟩} / √M` on the masks. -/
noncomputable def walsh : Matrix (Mask n) (Mask n) ℂ :=
  fun u s => ((walshSign u s * maskAmp n : ℝ) : ℂ)

/-- **The Walsh transform is unitary.** -/
theorem walsh_mem_unitaryGroup : (walsh : Matrix (Mask n) (Mask n) ℂ) ∈
    Matrix.unitaryGroup (Mask n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u u'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, walsh, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h : ∑ s : Mask n, walshSign s u * maskAmp n * (walshSign s u' * maskAmp n)
      = (maskAmp n * maskAmp n) * ∑ s, walshSign u s * walshSign u' s := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [walshSign_comm s u, walshSign_comm s u']
    ring
  rw [h, sum_walshSign_mul]
  split_ifs
  · rw [mul_comm, card_mul_maskAmp_sq, Complex.ofReal_one]
  · rw [mul_zero, Complex.ofReal_zero]

/-! ## The coefficient at `1_S` -/

/-- **The sign `(−1)^b`** of a Boolean answer. -/
def bsign (b : Bool) : ℝ := if b then -1 else 1

private lemma prod_ite_rectVerts (C : Rect (Fin n) (Fin n)) :
    ∏ v : Vert n, (if v ∈ rectVerts C then (-1 : ℝ) else 2) = 2 ^ #(rectVerts C)ᶜ := by
  rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const, card_rectVerts, prod_const]
  have : (univ.filter fun v : Vert n => v ∉ rectVerts C) = (rectVerts C)ᶜ := by
    ext v
    simp
  rw [this]
  norm_num

/-- `∑_s (−1)^{⟨1_S, s⟩} (−1)^{a_S(s)} = −2 · 2^{|Sᶜ|}`. -/
private lemma sum_walshSign_bsign (C : Rect (Fin n) (Fin n)) :
    ∑ s : Mask n, walshSign (rectMask C) s * bsign (decide (∀ v ∈ rectVerts C, s v = true))
      = -2 * 2 ^ #(rectVerts C)ᶜ := by
  -- `g₁ v b`: the character factor; `g₂ v b`: the character factor times `[b]` on `V(C)`
  let g₁ : Vert n → Bool → ℝ := fun v b =>
    if (decide (v ∈ rectVerts C) && b) = true then -1 else 1
  let g₂ : Vert n → Bool → ℝ := fun v b =>
    if v ∈ rectVerts C then (if b then -1 else 0) else 1
  have hpt : ∀ s : Mask n,
      walshSign (rectMask C) s * bsign (decide (∀ v ∈ rectVerts C, s v = true))
        = ∏ v, g₁ v (s v) - 2 * ∏ v, g₂ v (s v) := by
    intro s
    have hw : walshSign (rectMask C) s = ∏ v, g₁ v (s v) := rfl
    rw [hw]
    by_cases hs : ∀ v ∈ rectVerts C, s v = true
    · have h12 : ∏ v, g₂ v (s v) = ∏ v, g₁ v (s v) :=
        prod_congr rfl fun v _ => by
          by_cases hv : v ∈ rectVerts C
          · simp [g₁, g₂, hv, hs v hv]
          · simp [g₁, g₂, hv]
      rw [h12, bsign, decide_eq_true hs]
      simp only [ite_true]
      ring
    · have h0 : ∏ v, g₂ v (s v) = 0 := by
        simp only [not_forall, exists_prop] at hs
        obtain ⟨v, hv, hsv⟩ := hs
        exact prod_eq_zero (mem_univ v) (by simp [g₂, hv, hsv])
      rw [h0, bsign, decide_eq_false hs]
      simp only [Bool.false_eq_true, ite_false]
      ring
  simp_rw [hpt]
  rw [sum_sub_distrib, ← mul_sum, ← Fintype.prod_sum g₁, ← Fintype.prod_sum g₂]
  have h1 : ∏ v, ∑ b : Bool, g₁ v b = 0 := by
    obtain ⟨v, hv⟩ := (card_pos.mp (by rw [card_rectVerts]; norm_num) : (rectVerts C).Nonempty)
    exact prod_eq_zero (mem_univ v) (by simp [g₁, hv])
  have h2 : ∏ v, ∑ b : Bool, g₂ v b = 2 ^ #(rectVerts C)ᶜ := by
    rw [← prod_ite_rectVerts C]
    refine prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ rectVerts C
    · simp [g₂, hv]
    · simp [g₂, hv]
  rw [h1, h2]
  ring

/-- **The Walsh coefficient at `1_S`.** Let `C` be a rectangle with vertex set `S`, and sign the
uniform superposition of the masks by the answers `a_S(s) = ∏_{v ∈ S} s_v`. Its Walsh coefficient
at `1_S` is `−1/8`. -/
theorem walshCoeff_rectMask (C : Rect (Fin n) (Fin n)) :
    ∑ s : Mask n, walsh (rectMask C) s *
        (((maskAmp n * bsign (decide (∀ v ∈ rectVerts C, s v = true)) : ℝ)) : ℂ) = -1 / 8 := by
  have h : ∀ s : Mask n, walsh (rectMask C) s *
      (((maskAmp n * bsign (decide (∀ v ∈ rectVerts C, s v = true)) : ℝ)) : ℂ)
      = (((maskAmp n * maskAmp n) *
          (walshSign (rectMask C) s * bsign (decide (∀ v ∈ rectVerts C, s v = true))) : ℝ) : ℂ) :=
    fun s => by
      rw [walsh, ← Complex.ofReal_mul]
      congr 1
      ring
  simp_rw [h]
  rw [← Complex.ofReal_sum, ← mul_sum, sum_walshSign_bsign, maskAmp_sq, card_mask]
  have hcard : Fintype.card (Vert n) = 4 + #(rectVerts C)ᶜ := by
    rw [← card_rectVerts C, card_add_card_compl]
  rw [hcard, pow_add]
  push_cast
  have : (2 : ℝ) ^ #(rectVerts C)ᶜ ≠ 0 := by positivity
  field_simp
  norm_num

end QuantumQueryProblems.FourCycle
