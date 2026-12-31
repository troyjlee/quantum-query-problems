import QuantumQueryProblems.FourCycle.Subgraph.Laws

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: vertex masks and the Walsh transform

The finder part of milestone S5 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 4,
"Masks" and "Walsh amplitude"): the generalization of `Lower.Masks` from rectangles to the copies
of any pattern `H` (on `v` vertices) in any host `T : Host ι W n`.

* **The promise.** `T.Promised H` is the subtype of inputs whose graph has at most one copy of
  `H`; for the square host a decider of the frozen form `PromisedCopies H n n` is a decider on
  these (`xorComputes_square`). An input with exactly one copy has a slot copy `C` that is its
  only present copy (`exists_uniqueCopy_of_card_eq_one`).
* **Masks.** A mask `s : W → Bool` keeps the vertices `w` with `s w = true`; it keeps a slot
  (`Host.Keeps`) when it keeps both endpoints. The masked input `T.maskIn s x` keeps the slots of
  `x` that are set and kept; erased vertices stay in the vertex set, isolated. `T.maskIdx s` sends
  a kept slot to itself and an erased one to `none`, so the library's padded read of `x` along
  `T.maskIdx s` is the masked input (`padRead_maskIdx`). A set of slots is present in the masked
  input iff it is present in `x` and all its vertices are kept (`present_maskIn_iff`), so masking
  removes copies and keeps the promise (`copies_maskIn_subset`, `card_copies_maskIn_le`), and if
  `C` is the only copy of `x` the answer on mask `s` is `∏_{w ∈ V(C)} s_w`, where `V(C) = T.verts C`
  is the set of endpoints of the slots of `C` (`answer_maskIn`).
* **Decoding.** `vertMask S` is the indicator `1_S` of a vertex set and `maskSet u` the vertex set
  of a mask, with `maskSet (vertMask S) = S` (`maskSet_vertMask`).
* **The Walsh transform** on the masks: `walsh u s = (−1)^{⟨u, s⟩}/√M` with `M = 2^{|W|}`
  (`walshSign`, `maskAmp`, `walsh`), unitary (`walsh_mem_unitaryGroup`, from the orthogonality of
  the characters, `sum_walshSign_mul`). For a nonempty vertex set `S`, the coefficient at `1_S` of
  the uniform superposition signed by the answers `a_S(s) = ∏_{w ∈ S} s_w` is
  `∑_s walsh(1_S, s) M^{-1/2} (−1)^{a_S(s)} = −2(−1)^{|S|} 2^{−|S|}` (`walshCoeff_vertMask`): the
  parity of the bits of `S` has mean zero, `(−1)^{a_S}` differs from `1` only on the masks keeping
  all of `S`, and the coordinates outside `S` factor out. Its modulus `2^{1−|S|}` is the plan's
  Walsh amplitude `2^{1−v}` when `|S| = v`; at `|S| = 4` it is the `−1/8` of
  `walshCoeff_rectMask` (`walshCoeff_vertMask_of_card_eq_four`).

The Walsh transform is a function of the vertex type alone; the definitions repeat those of
`Lower.Masks` (which fix `Vert n = Fin n ⊕ Fin n` and `|S| = 4`) for any finite vertex type, and
reuse its sign `bsign`.
-/

open QuantumQueryComplexity Finset
open scoped Matrix

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

namespace Host

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ## The promise -/

/-- **The promised inputs** of the host: the graph of the input has at most one copy of `H`. -/
abbrev Promised : Type := {x : ι → Bool // (copies H (T.graph x)).card ≤ 1}

variable {T H}

/-- **An input with exactly one copy** has a slot copy that is its only present copy. -/
theorem exists_uniqueCopy_of_card_eq_one {x : ι → Bool} (hx : (copies H (T.graph x)).card = 1) :
    ∃ C ∈ T.slotCopies H, UniqueCopy T H C x := by
  rw [card_copies_graph, card_eq_one] at hx
  obtain ⟨C, hC⟩ := hx
  have hmem : ∀ C', C' ∈ T.slotCopies H ∧ Present C' x ↔ C' = C := fun C' => by
    rw [← mem_singleton, ← hC, mem_filter]
    rfl
  refine ⟨C, ((hmem C).2 rfl).1, fun C' hC' => ?_⟩
  exact ⟨fun h => (hmem C').1 ⟨hC', h⟩, fun h => ((hmem C').2 h).2⟩

/-! ## Masks -/

variable (T)

/-- The mask `s` **keeps** the slot `i` when it keeps both endpoints of `i`. -/
def Keeps (s : W → Bool) (i : ι) : Prop := ∀ w ∈ T.ends i, s w = true

instance (s : W → Bool) : DecidablePred (T.Keeps s) := fun _ => by
  unfold Keeps; infer_instance

/-- **The masked input**: a slot survives when it is set in `x` and both of its endpoints are
kept. Erased vertices stay in the vertex set, isolated. -/
def maskIn (s : W → Bool) (x : ι → Bool) : ι → Bool := fun i => x i && decide (T.Keeps s i)

/-- **The index restriction of a mask**: a kept slot is sent to itself, an erased slot to `none`
(a known zero). -/
def maskIdx (s : W → Bool) : ι → Option ι := fun i => if T.Keeps s i then some i else none

/-- The library's padded read along `T.maskIdx s` is the masked input. -/
theorem padRead_maskIdx (s : W → Bool) (x : ι → Bool) :
    padRead (T.maskIdx s) x = T.maskIn s x := by
  funext i
  by_cases h : T.Keeps s i
  · simp only [padRead, maskIdx, h, ite_true, maskIn, decide_true, Bool.and_true]
  · simp only [padRead, maskIdx, h, ite_false, maskIn, decide_false, Bool.and_false]

variable {T}

/-- **A set of slots is present in the masked input** iff it is present in `x` and the mask keeps
all of its vertices. -/
theorem present_maskIn_iff {S : Finset ι} {s : W → Bool} {x : ι → Bool} :
    Present S (T.maskIn s x) ↔ Present S x ∧ ∀ w ∈ T.verts S, s w = true := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun w hw => ?_⟩
    · have hi' := h i hi
      simp only [maskIn, Bool.and_eq_true] at hi'
      exact hi'.1
    · obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
      have hi' := h i hi
      simp only [maskIn, Bool.and_eq_true, decide_eq_true_eq] at hi'
      exact hi'.2 w hwi
  · rintro ⟨hx, hs⟩ i hi
    simp only [maskIn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hx i hi, fun w hw => hs w (T.mem_verts.2 ⟨i, hi, hw⟩)⟩

variable (T H)

/-- **Masking removes copies.** -/
theorem copies_maskIn_subset (s : W → Bool) (x : ι → Bool) :
    copies H (T.graph (T.maskIn s x)) ⊆ copies H (T.graph x) := by
  rw [copies_graph, copies_graph]
  refine image_subset_image fun S hS => ?_
  rw [mem_filter] at hS ⊢
  exact ⟨hS.1, (present_maskIn_iff.1 hS.2).1⟩

/-- **Masking keeps the promise**: the masked input has no more copies than `x`. -/
theorem card_copies_maskIn_le (s : W → Bool) (x : ι → Bool) :
    (copies H (T.graph (T.maskIn s x))).card ≤ (copies H (T.graph x)).card :=
  card_le_card (copies_maskIn_subset T H s x)

variable {T H}

/-- **The answer on a masked input.** If `C` is the only copy present in `x`, the masked input
has a copy exactly when the mask keeps the vertices `V(C)` of `C`: the answer is
`a(s) = ∏_{w ∈ V(C)} s_w`. -/
theorem answer_maskIn {C : Finset ι} (hC : C ∈ T.slotCopies H) {x : ι → Bool}
    (hx : UniqueCopy T H C x) (s : W → Bool) :
    answer H (T.graph (T.maskIn s x)) = decide (∀ w ∈ T.verts C, s w = true) := by
  rw [Bool.eq_iff_iff, answer_graph, decide_eq_true_iff]
  constructor
  · rintro ⟨S, hS, hP⟩
    obtain ⟨hPx, hs⟩ := present_maskIn_iff.1 hP
    rwa [(hx S hS).1 hPx] at hs
  · intro hs
    exact ⟨C, hC, present_maskIn_iff.2 ⟨(hx C hC).2 rfl, hs⟩⟩

/-! ## The square host -/

/-- **The square host's promise is the frozen one**: a decider for the frozen promised inputs
`PromisedCopies H n n` (the cross-edge bits of `bipGraph x` with at most one copy) is a decider,
with the same error, on the promised inputs of the square host `square n`. -/
theorem xorComputes_square {X : Type} [Fintype X] [DecidableEq X]
    {A : QAlg (Fin n × Fin n) Bool Bool X} {t : ℕ} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) ε) :
    XorComputesWithErrorOn A t (fun x : (square n).Promised H => x.1)
      (fun x => answer H ((square n).graph x.1)) ε := by
  intro x
  have h := hA ⟨x.1, by rw [← square_graph]; exact x.2⟩
  simpa only [square_graph] using h

end Host

/-! ## Decoding a mask -/

/-- **The mask `1_S`** keeping exactly the vertices of `S`. -/
def vertMask (S : Finset W) : W → Bool := fun w => decide (w ∈ S)

/-- **The vertex set of a mask**: its kept vertices. -/
def maskSet (u : W → Bool) : Finset W := univ.filter fun w => u w = true

/-- `1_S` decodes to `S`. -/
theorem maskSet_vertMask (S : Finset W) : maskSet (vertMask S) = S := by
  ext w
  simp [maskSet, vertMask]

/-! ## The Walsh transform on masks -/

/-- **The Walsh sign** `(−1)^{⟨u, s⟩}`. -/
def walshSign (u s : W → Bool) : ℝ := ∏ w, if (u w && s w) = true then -1 else 1

theorem walshSign_comm (u s : W → Bool) : walshSign u s = walshSign s u := by
  simp only [walshSign, Bool.and_comm]

theorem card_mask : Fintype.card (W → Bool) = 2 ^ Fintype.card W := by
  rw [Fintype.card_fun, Fintype.card_bool]

/-- **Orthogonality of the Walsh characters**:
`∑_s (−1)^{⟨u, s⟩} (−1)^{⟨u', s⟩} = M [u = u']`. -/
theorem sum_walshSign_mul (u u' : W → Bool) :
    ∑ s, walshSign u s * walshSign u' s
      = if u = u' then (Fintype.card (W → Bool) : ℝ) else 0 := by
  have h : ∀ s : W → Bool, walshSign u s * walshSign u' s
      = ∏ w, ((if (u w && s w) = true then (-1 : ℝ) else 1) *
          (if (u' w && s w) = true then -1 else 1)) := fun s => by
    rw [walshSign, walshSign, ← prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun w (b : Bool) => (if (u w && b) = true then (-1 : ℝ) else 1) *
    (if (u' w && b) = true then -1 else 1))]
  have h2 : ∀ w, (∑ b : Bool, (if (u w && b) = true then (-1 : ℝ) else 1) *
      (if (u' w && b) = true then -1 else 1)) = if u w = u' w then 2 else 0 := by
    intro w
    cases u w <;> cases u' w <;> norm_num [Fintype.sum_bool]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero, card_mask, prod_const, card_univ]
  by_cases huu : u = u'
  · simp [huu]
  · have : ¬ ∀ w, u w = u' w := fun hw => huu (funext hw)
    simp only [this, huu, ite_false]

variable (W) in
/-- The normalization `M^{-1/2}`, the amplitude of each mask in the uniform superposition. -/
noncomputable def maskAmp : ℝ := (Real.sqrt (Fintype.card (W → Bool)))⁻¹

private lemma card_mask_pos : (0 : ℝ) < Fintype.card (W → Bool) := by
  exact_mod_cast Fintype.card_pos

private lemma maskAmp_sq : maskAmp W * maskAmp W = (Fintype.card (W → Bool) : ℝ)⁻¹ := by
  rw [maskAmp, ← mul_inv, Real.mul_self_sqrt card_mask_pos.le]

variable (W) in
/-- `M · M^{-1} = 1`: the uniform superposition is a unit vector. -/
theorem card_mul_maskAmp_sq : (Fintype.card (W → Bool) : ℝ) * (maskAmp W * maskAmp W) = 1 := by
  rw [maskAmp_sq, mul_inv_cancel₀ card_mask_pos.ne']

/-- **The Walsh transform** `walsh u s = (−1)^{⟨u, s⟩} / √M` on the masks. -/
noncomputable def walsh : Matrix (W → Bool) (W → Bool) ℂ :=
  fun u s => ((walshSign u s * maskAmp W : ℝ) : ℂ)

/-- **The Walsh transform is unitary.** -/
theorem walsh_mem_unitaryGroup :
    (walsh : Matrix (W → Bool) (W → Bool) ℂ) ∈ Matrix.unitaryGroup (W → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u u'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, walsh, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h : ∑ s : W → Bool, walshSign s u * maskAmp W * (walshSign s u' * maskAmp W)
      = (maskAmp W * maskAmp W) * ∑ s, walshSign u s * walshSign u' s := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [walshSign_comm s u, walshSign_comm s u']
    ring
  rw [h, sum_walshSign_mul]
  split_ifs
  · rw [mul_comm, card_mul_maskAmp_sq, Complex.ofReal_one]
  · rw [mul_zero, Complex.ofReal_zero]

/-! ## The coefficient at `1_S` -/

private lemma prod_ite_mem (S : Finset W) :
    ∏ w : W, (if w ∈ S then (-1 : ℝ) else 2) = (-1) ^ S.card * 2 ^ Sᶜ.card := by
  have hc : (univ.filter fun w : W => w ∉ S) = Sᶜ := by
    ext w
    simp
  rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const, prod_const, hc]

/-- `∑_s (−1)^{⟨1_S, s⟩} (−1)^{a_S(s)} = −2 (−1)^{|S|} 2^{|Sᶜ|}` for a nonempty `S`. -/
private lemma sum_walshSign_bsign (S : Finset W) (hS : S.Nonempty) :
    ∑ s : W → Bool, walshSign (vertMask S) s * bsign (decide (∀ w ∈ S, s w = true))
      = -2 * ((-1) ^ S.card * 2 ^ Sᶜ.card) := by
  -- `g₁ w b`: the character factor; `g₂ w b`: the character factor times `[b]` on `S`
  let g₁ : W → Bool → ℝ := fun w b =>
    if (decide (w ∈ S) && b) = true then -1 else 1
  let g₂ : W → Bool → ℝ := fun w b =>
    if w ∈ S then (if b then -1 else 0) else 1
  have hpt : ∀ s : W → Bool,
      walshSign (vertMask S) s * bsign (decide (∀ w ∈ S, s w = true))
        = ∏ w, g₁ w (s w) - 2 * ∏ w, g₂ w (s w) := by
    intro s
    have hw : walshSign (vertMask S) s = ∏ w, g₁ w (s w) := rfl
    rw [hw]
    by_cases hs : ∀ w ∈ S, s w = true
    · have h12 : ∏ w, g₂ w (s w) = ∏ w, g₁ w (s w) :=
        prod_congr rfl fun w _ => by
          by_cases hw : w ∈ S
          · simp [g₁, g₂, hw, hs w hw]
          · simp [g₁, g₂, hw]
      rw [h12, bsign, decide_eq_true hs]
      simp only [ite_true]
      ring
    · have h0 : ∏ w, g₂ w (s w) = 0 := by
        simp only [not_forall, exists_prop] at hs
        obtain ⟨w, hw, hsw⟩ := hs
        exact prod_eq_zero (mem_univ w) (by simp [g₂, hw, hsw])
      rw [h0, bsign, decide_eq_false hs]
      simp only [Bool.false_eq_true, ite_false]
      ring
  simp_rw [hpt]
  rw [sum_sub_distrib, ← mul_sum, ← Fintype.prod_sum g₁, ← Fintype.prod_sum g₂]
  have h1 : ∏ w, ∑ b : Bool, g₁ w b = 0 := by
    obtain ⟨w, hw⟩ := hS
    exact prod_eq_zero (mem_univ w) (by simp [g₁, hw])
  have h2 : ∏ w, ∑ b : Bool, g₂ w b = (-1) ^ S.card * 2 ^ Sᶜ.card := by
    rw [← prod_ite_mem S]
    refine prod_congr rfl fun w _ => ?_
    by_cases hw : w ∈ S
    · simp [g₂, hw]
    · simp [g₂, hw]
  rw [h1, h2]
  ring

/-- **The Walsh coefficient at `1_S`.** Let `S` be a nonempty vertex set, and sign the uniform
superposition of the masks by the answers `a_S(s) = ∏_{w ∈ S} s_w`. Its Walsh coefficient at
`1_S` is `−2(−1)^{|S|} 2^{−|S|} = (−1)^{|S|+1} · 2 / 2^{|S|}`, of modulus `2^{1−|S|}`. -/
theorem walshCoeff_vertMask (S : Finset W) (hS : S.Nonempty) :
    ∑ s : W → Bool, walsh (vertMask S) s *
        (((maskAmp W * bsign (decide (∀ w ∈ S, s w = true)) : ℝ)) : ℂ)
      = (((-1) ^ (S.card + 1) * 2 / 2 ^ S.card : ℝ) : ℂ) := by
  have h : ∀ s : W → Bool, walsh (vertMask S) s *
      (((maskAmp W * bsign (decide (∀ w ∈ S, s w = true)) : ℝ)) : ℂ)
      = (((maskAmp W * maskAmp W) *
          (walshSign (vertMask S) s * bsign (decide (∀ w ∈ S, s w = true))) : ℝ) : ℂ) :=
    fun s => by
      rw [walsh, ← Complex.ofReal_mul]
      congr 1
      ring
  simp_rw [h]
  rw [← Complex.ofReal_sum, ← mul_sum, sum_walshSign_bsign S hS, maskAmp_sq, card_mask]
  congr 1
  have hcard : Fintype.card W = S.card + Sᶜ.card := (card_add_card_compl S).symm
  rw [hcard, pow_add]
  push_cast
  have : (2 : ℝ) ^ Sᶜ.card ≠ 0 := by positivity
  have : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp
  ring

/-- **Regression against `walshCoeff_rectMask`** of `Lower.Masks`: for a set of four vertices (the
vertex set of a rectangle) the coefficient is `−1/8`. -/
theorem walshCoeff_vertMask_of_card_eq_four (S : Finset W) (hS : S.card = 4) :
    ∑ s : W → Bool, walsh (vertMask S) s *
        (((maskAmp W * bsign (decide (∀ w ∈ S, s w = true)) : ℝ)) : ℂ) = -1 / 8 := by
  rw [walshCoeff_vertMask S (card_pos.1 (by omega)), hS]
  norm_num

end QuantumQueryProblems.FourCycle.Subgraph
