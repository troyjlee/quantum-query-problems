import QuantumQueryProblems.FourCycle.Subgraph.Finder
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Conditioning
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Readout

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option synthInstance.maxSize 1600

/-!
# Retaining exactly one copy, and a finder from a promised decider

Item 2 of G2 (`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, section 7) and
`high-girth-certificates.tex`, p. 2, "Retaining exactly one copy".

## Thinning

Let `F` be a family of `m`-sets of coordinates with `|F| p^m = 1`, and let
`W = ∑_{C ≠ C', C ∩ C' ≠ ∅} p^{|C ∪ C'|}` be its overlap sum (`overlapSum`; `|C ∪ C'| =
2m − |C ∩ C'|`, the note's form). Keep each coordinate independently with probability
`r = 2^{−1/m}`, and let `Z` count the certificates whose bits are one and which are kept. Then
`E Z = |F|(pr)^m = 1/2` and `E Z(Z − 1) ≤ |F|²(pr)^{2m} + W = 1/4 + W`, separating the pairs with
disjoint edge sets from the rest, so `Pr[Z = 1] ≥ E[2Z − Z²] ≥ 1/4 − W`. The kept set is
independent of the input, so some fixed set `y` of kept coordinates does as well as the average
(`exists_mask_unique`): `Pr_x[exactly one C ∈ F is one on x and kept by y] ≥ 1/4 − W`.

## A finder from a promised decider

The note converts a promise decider into a finder by binary splitting with amplified tests, at
a polylogarithmic cost. Here the finder is the masked finder of the subgraph track
(`Subgraph.Finder`, section 4 of the plan), which costs a constant factor: on a host `T`, from an
XOR decider `A` for the promised inputs (`T.Promised H`, at most one copy) with `t` queries and
error `1/3`, `T.maskedFinder A t (2v + 4)` outputs the vertex set `V(C)` of the only copy `C` of an
input with probability at least `(9/4)·4^{−v}` after `96(v + 2)t` value queries
(`maskedFinder_prob`). The edge set is then read off: `edgeFinder T H A t` simulates the finder
with `192(v + 2)t` XOR queries (`QAlg.simToXor`), then makes `v²` reads along `Host.verQry`, as
the verifier of `Subgraph.Verifier` does: the slots inside the output in a fixed enumeration,
padded with an arbitrary slot once the enumeration is exhausted and cut off after `v²` reads (so on
an output of more than `v` vertices some inner slots may go unread, and on a small output the
padding reads may fall outside it); every slot inside an output of at most `v` vertices is read
(`Host.exists_verQry_eq`). It outputs a candidate if there is one, a copy of `H` whose vertices lie
in the output and whose slots were all read present, and `∅` otherwise (`readCopy`; on an input
whose only copy is `C`, reading inside `V(C)`, which has at most `v` vertices, gives `C`,
`readCopy_verts`). So on every input whose only copy is `C`
it outputs `C` with probability at least `(9/4)·4^{−v}` after
`edgeQueries v t = 192(v + 2)t + v²` XOR queries (`edgeFinder_spec`). Every input is charged the
same number of queries.

## Masked inputs

`slotMask s` sends a slot `i` with `s i = true` to itself and the others to `none`, so the
restricted algorithm `A.restrictIdx (slotMask s)` reads the input `x` masked by `s`
(`padRead_slotMask`: `x i && s i`). For a family `F` containing every copy kept by `s`, the masked
edge finder finds, with probability at least `(9/4)·4^{−v}`, a certificate of `F` that is one on
`x` whenever exactly one copy is one on `x` and kept by `s`, so its average success under the
product law is at least `(9/4)·4^{−v}` times the probability of that event
(`le_avgXorSuccessProb_edgeFinder`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity Finset

/-! ## Thinning -/

section Thinning

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The overlap sum** `W = ∑_{C ≠ C', C ∩ C' ≠ ∅} p^{|C ∪ C'|}` of a family. -/
noncomputable def overlapSum (F : Finset (Finset ι)) (p : ℝ) : ℝ :=
  ∑ C ∈ F, ∑ C' ∈ F.filter (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty), p ^ (C ∪ C').card

/-- The number of certificates of `F` whose bits are one in both `x` and `y`. -/
noncomputable def bothCount (F : Finset (Finset ι)) (x y : ι → Bool) : ℕ :=
  (F.filter fun C => Present C x ∧ Present C y).card

theorem present_union_iff {U R : Finset ι} {x : ι → Bool} :
    Present (U ∪ R) x ↔ Present U x ∧ Present R x := by
  simp only [Present, mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hU, hR⟩ i (hi | hi)
    exacts [hU i hi, hR i hi]

/-- `E 1[S is one] = p^{|S|}` under the product law. -/
theorem sum_bernMass_present (p : ℝ) (S : Finset ι) :
    ∑ x : ι → Bool, bernMass p x * (if Present S x then (1 : ℝ) else 0) = p ^ S.card := by
  rw [← sum_bernMass_eq_pow_card p S (Present S) fun _ => Iff.rfl]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- `1[Z = 1] ≥ 2Z − Z²` for a natural number `Z`. -/
private lemma two_mul_sub_sq_le (Z : ℕ) :
    2 * (Z : ℝ) - (Z : ℝ) ^ 2 ≤ if Z = 1 then 1 else 0 := by
  rcases Nat.lt_or_ge Z 2 with h | h
  · interval_cases Z <;> norm_num
  · rw [ite_eq_right (by omega)]
    have : (2 : ℝ) ≤ Z := by exact_mod_cast h
    nlinarith

/-- The count as a sum of indicators. -/
private lemma bothCount_eq_sum (F : Finset (Finset ι)) (x y : ι → Bool) :
    (bothCount F x y : ℝ) = ∑ C ∈ F, (if Present C x then (1 : ℝ) else 0) *
      (if Present C y then (1 : ℝ) else 0) := by
  rw [bothCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun C _ => ?_
  by_cases hx : Present C x <;> by_cases hy : Present C y <;> simp [hx, hy]

/-- The square of the count as a sum over pairs. -/
private lemma bothCount_sq (F : Finset (Finset ι)) (x y : ι → Bool) :
    (bothCount F x y : ℝ) ^ 2 = ∑ C ∈ F, ∑ C' ∈ F,
      (if Present (C ∪ C') x then (1 : ℝ) else 0) *
        (if Present (C ∪ C') y then (1 : ℝ) else 0) := by
  rw [sq, bothCount_eq_sum, sum_mul_sum]
  refine sum_congr rfl fun C _ => sum_congr rfl fun C' _ => ?_
  simp only [present_union_iff]
  by_cases hx : Present C x <;> by_cases hy : Present C y <;> by_cases hx' : Present C' x <;>
    by_cases hy' : Present C' y <;> simp [hx, hy, hx', hy']

/-- The expectation of a product indicator over two independent product laws. -/
private lemma sum_sum_present (p r : ℝ) (S : Finset ι) :
    ∑ y : ι → Bool, bernMass r y * ∑ x : ι → Bool, bernMass p x *
      ((if Present S x then (1 : ℝ) else 0) * (if Present S y then (1 : ℝ) else 0))
      = (p * r) ^ S.card := by
  have h : ∀ y : ι → Bool, ∑ x : ι → Bool, bernMass p x *
      ((if Present S x then (1 : ℝ) else 0) * (if Present S y then (1 : ℝ) else 0))
      = p ^ S.card * (if Present S y then (1 : ℝ) else 0) := fun y => by
    rw [← sum_bernMass_present p S, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [h]
  rw [mul_pow, ← sum_bernMass_present r S, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Exchanging a finite sum with two averages. -/
private lemma swap_sum {α : Type} (s : Finset α) (w u : (ι → Bool) → ℝ)
    (f : α → (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ y, w y * ∑ x, u x * ∑ a ∈ s, f a x y = ∑ a ∈ s, ∑ y, w y * ∑ x, u x * f a x y := by
  simp only [mul_sum]
  calc _ = ∑ y, ∑ a ∈ s, ∑ x, w y * (u x * f a x y) := sum_congr rfl fun y _ => sum_comm
    _ = _ := sum_comm

/-- **Some fixed thinning retains exactly one certificate with probability at least `1/4 − W`**:
for a family `F` of `m`-sets with `|F| p^m = 1`, `0 ≤ p ≤ 1`, there is a set `y` of kept
coordinates with `Pr_x[exactly one C ∈ F is one on x and kept by y] ≥ 1/4 − W`,
`W = overlapSum F p`. -/
theorem exists_mask_unique {F : Finset (Finset ι)} {m : ℕ} (hm : m ≠ 0)
    (hF : ∀ C ∈ F, C.card = m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hFp : (F.card : ℝ) * p ^ m = 1) :
    ∃ y : ι → Bool, 1 / 4 - overlapSum F p
      ≤ ∑ x : ι → Bool, bernMass p x * (if bothCount F x y = 1 then (1 : ℝ) else 0) := by
  set r : ℝ := (1 / 2 : ℝ) ^ ((m : ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hm))
  have hrm : r ^ m = 1 / 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ (by exact_mod_cast hm), Real.rpow_one]
  have hpr0 : 0 ≤ p * r := mul_nonneg hp0 hr0.le
  have hpr1 : p * r ≤ p := mul_le_of_le_one_right hp0 hr1.le
  set G : (ι → Bool) → ℝ := fun y =>
    ∑ x : ι → Bool, bernMass p x * (if bothCount F x y = 1 then (1 : ℝ) else 0) with hG
  set E : (ι → Bool) → ℝ := fun y => ∑ x : ι → Bool, bernMass p x *
    (2 * (bothCount F x y : ℝ) - (bothCount F x y : ℝ) ^ 2) with hE
  have hEG : ∀ y, E y ≤ G y := fun y =>
    sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (two_mul_sub_sq_le _) (bernMass_nonneg hp0 hp1 x)
  -- the average of `E` over the kept sets
  have hlin : ∑ y : ι → Bool, bernMass r y * E y
      = 2 * ∑ C ∈ F, (p * r) ^ C.card - ∑ C ∈ F, ∑ C' ∈ F, (p * r) ^ (C ∪ C').card := by
    have h1 : ∑ y : ι → Bool, bernMass r y * ∑ x : ι → Bool, bernMass p x * (bothCount F x y : ℝ)
        = ∑ C ∈ F, (p * r) ^ C.card := by
      simp_rw [bothCount_eq_sum]
      rw [swap_sum]
      exact sum_congr rfl fun C _ => sum_sum_present p r C
    have h2 : ∑ y : ι → Bool, bernMass r y * ∑ x : ι → Bool, bernMass p x *
        (bothCount F x y : ℝ) ^ 2 = ∑ C ∈ F, ∑ C' ∈ F, (p * r) ^ (C ∪ C').card := by
      simp_rw [bothCount_sq]
      rw [swap_sum]
      refine sum_congr rfl fun C _ => ?_
      rw [swap_sum]
      exact sum_congr rfl fun C' _ => sum_sum_present p r (C ∪ C')
    rw [← h1, ← h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [hE, mul_sub, sum_sub_distrib, mul_sum]
    ring_nf
  -- the bound on the pair sum
  have hpair : ∑ C ∈ F, ∑ C' ∈ F, (p * r) ^ (C ∪ C').card
      ≤ ∑ C ∈ F, (p * r) ^ C.card + (F.card : ℝ) ^ 2 * (p * r) ^ (2 * m) + overlapSum F p := by
    have hC : ∀ C ∈ F, ∑ C' ∈ F, (p * r) ^ (C ∪ C').card
        ≤ (p * r) ^ C.card + (F.card : ℝ) * (p * r) ^ (2 * m)
          + ∑ C' ∈ F.filter (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty), p ^ (C ∪ C').card := by
      intro C hCF
      rw [← sum_filter_add_sum_filter_not F (fun C' => C' = C), filter_eq' F C, ite_eq_left hCF,
        sum_singleton, union_self, add_assoc]
      refine add_le_add le_rfl ?_
      rw [← sum_filter_add_sum_filter_not (F.filter fun C' => ¬ C' = C)
        (fun C' => (C ∩ C').Nonempty), filter_filter, filter_filter, add_comm]
      refine add_le_add ?_ ?_
      · calc ∑ C' ∈ F.filter (fun C' => ¬ C' = C ∧ ¬ (C ∩ C').Nonempty), (p * r) ^ (C ∪ C').card
            = ∑ C' ∈ F.filter (fun C' => ¬ C' = C ∧ ¬ (C ∩ C').Nonempty), (p * r) ^ (2 * m) := by
              refine sum_congr rfl fun C' hC' => ?_
              rw [mem_filter] at hC'
              rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2
                (not_nonempty_iff_eq_empty.1 hC'.2.2)), hF C hCF, hF C' hC'.1, two_mul]
          _ ≤ ∑ C' ∈ F, (p * r) ^ (2 * m) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = (F.card : ℝ) * (p * r) ^ (2 * m) := by rw [sum_const, nsmul_eq_mul]
      · exact sum_le_sum fun C' _ => pow_le_pow_left₀ hpr0 hpr1 _
    calc ∑ C ∈ F, ∑ C' ∈ F, (p * r) ^ (C ∪ C').card
        ≤ ∑ C ∈ F, ((p * r) ^ C.card + (F.card : ℝ) * (p * r) ^ (2 * m)
          + ∑ C' ∈ F.filter (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty), p ^ (C ∪ C').card) :=
          sum_le_sum hC
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, overlapSum]
          ring
  have hmass : ∑ C ∈ F, (p * r) ^ C.card = 1 / 2 := by
    rw [sum_congr rfl fun C hC => by rw [hF C hC], sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc,
      hFp, hrm, one_mul]
  have hsq : (F.card : ℝ) ^ 2 * (p * r) ^ (2 * m) = 1 / 4 := by
    have e : (F.card : ℝ) ^ 2 * (p * r) ^ (2 * m) = ((F.card : ℝ) * p ^ m) ^ 2 * (r ^ m) ^ 2 := by
      ring
    rw [e, hFp, hrm]
    norm_num
  have havg : 1 / 4 - overlapSum F p ≤ ∑ y : ι → Bool, bernMass r y * G y := by
    calc 1 / 4 - overlapSum F p ≤ ∑ y : ι → Bool, bernMass r y * E y := by
          rw [hlin]
          linarith
      _ ≤ ∑ y : ι → Bool, bernMass r y * G y :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hEG y)
            (bernMass_nonneg hr0.le hr1.le y)
  by_contra hno
  simp only [not_exists, not_le] at hno
  have hpos : ∀ y : ι → Bool, 0 < bernMass r y := fun y =>
    prod_pos fun _ _ => by split_ifs <;> linarith
  have hlt : ∑ y : ι → Bool, bernMass r y * G y
      < ∑ y : ι → Bool, bernMass r y * (1 / 4 - overlapSum F p) :=
    sum_lt_sum_of_nonempty univ_nonempty fun y _ => mul_lt_mul_of_pos_left (hno y) (hpos y)
  rw [← sum_mul, sum_bernMass, one_mul] at hlt
  linarith

end Thinning

/-! ## The edge finder -/

section EdgeFinder

variable {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- `xorSuccessProbOn` is monotone in the success relation. -/
theorem xorSuccessProbOn_mono {O W' Y : Type} [Fintype W'] [DecidableEq W'] [DecidableEq O]
    [Fintype Y] (A : QAlg ι Bool O W') (q : ℕ) (read : Y → ι → Bool) {G G' : Y → O → Prop}
    [∀ y, DecidablePred (G y)] [∀ y, DecidablePred (G' y)] (y : Y)
    (h : ∀ o, G y o → G' y o) :
    xorSuccessProbOn A q read G y ≤ xorSuccessProbOn A q read G' y := by
  rw [xorSuccessProbOn, xorSuccessProbOn, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine sum_le_sum fun c _ => ?_
  by_cases hg : G y (A.readout c)
  · rw [ite_eq_left hg, ite_eq_left (h _ hg)]
  · rw [ite_eq_right hg]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty ι]

/-- The candidates read from the output `S`: the copies of `H` whose vertices lie in `S` and
whose slots were all read as one. -/
noncomputable def readCands (S : Finset W) (bits : Fin (Fintype.card V ^ 2) → Bool) :
    Finset (Finset ι) :=
  (T.slotCopies H).filter fun C => T.verts C ⊆ S ∧
    ∀ i ∈ C, ∃ k, T.verQry (Fintype.card V) S k = i ∧ bits k = true

/-- **The copy read off the output `S`**: a candidate, if there is one. -/
noncomputable def readCopy (S : Finset W) (bits : Fin (Fintype.card V ^ 2) → Bool) :
    Finset ι :=
  if h : (readCands T H S bits).Nonempty then h.choose else ∅

variable {T H}

/-- **Reading inside `V(C)` gives `C`** on an input whose only copy is `C`. -/
theorem readCopy_verts {C : Finset ι} (hC : C ∈ T.slotCopies H) {y : ι → Bool}
    (hy : UniqueCopy T H C y) :
    readCopy T H (T.verts C) (fun k => y (T.verQry (Fintype.card V) (T.verts C) k)) = C := by
  set bits : Fin (Fintype.card V ^ 2) → Bool :=
    fun k => y (T.verQry (Fintype.card V) (T.verts C) k)
  have hmem : ∀ C', C' ∈ readCands T H (T.verts C) bits ↔ C' = C := by
    intro C'
    rw [readCands, mem_filter]
    constructor
    · rintro ⟨hC', -, hread⟩
      refine (hy C' hC').1 fun i hi => ?_
      obtain ⟨k, rfl, hk⟩ := hread i hi
      exact hk
    · intro hCC
      rw [hCC]
      refine ⟨hC, subset_refl _, fun i hi => ?_⟩
      have hin : i ∈ T.inner (T.verts C) :=
        T.mem_inner.2 fun w hw => T.mem_verts.2 ⟨i, hi, hw⟩
      obtain ⟨k, hk⟩ := Host.exists_verQry_eq (Host.card_verts_le hC) hin
      exact ⟨k, hk, by simp only [bits, hk]; exact (hy C hC).2 rfl i hi⟩
  have hne : (readCands T H (T.verts C) bits).Nonempty := ⟨C, (hmem C).2 rfl⟩
  simp only [readCopy, hne, ↓reduceDIte]
  exact (hmem _).1 hne.choose_spec

variable (T H)

/-- The XOR-query count of the edge finder: `192(v + 2)t + v²`. -/
def edgeQueries (v t : ℕ) : ℕ := 2 * (96 * (v + 2) * t) + v ^ 2

/-- **The edge finder**: the masked finder at `k = 2v + 4`, simulated with XOR queries, followed
by `v²` reads along `Host.verQry` (the slots inside its output in a fixed enumeration, padded with
an arbitrary slot and cut off after `v²` reads, so they cover the inside of every output of at most
`v` vertices) and `readCopy`. -/
noncomputable def edgeFinder (A : QAlg ι Bool Bool X) (t : ℕ) :=
  appendRead (((T.maskedFinder A t (2 * Fintype.card V + 4)).simToXor
      (96 * (Fintype.card V + 2) * t)))
    (2 * (96 * (Fintype.card V + 2) * t)) (T.verQry (Fintype.card V)) (readCopy T H)

variable {T H}

/-- **The edge finder finds the only copy**: for an XOR decider `A` of the promised inputs with
`t` queries and error `1/3`, on every input `read y` whose only copy is `C`, the edge finder
outputs an edge set satisfying `Good y` with probability at least `(9/4)·4^{−v}` after
`192(v + 2)t + v²` XOR queries, provided `Good y C`. -/
theorem edgeFinder_spec (hE : H.edgeFinset.Nonempty) (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {Y : Type} [Fintype Y] (read : Y → ι → Bool) (Good : Y → Finset ι → Prop)
    [∀ y, DecidablePred (Good y)] (y : Y) {C : Finset ι} (hC : C ∈ T.slotCopies H)
    (hu : UniqueCopy T H C (read y)) (hG : Good y C) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ xorSuccessProbOn (edgeFinder T H A t) (edgeQueries (Fintype.card V) t) read Good y := by
  rw [edgeFinder, edgeQueries, xorSuccessProbOn_appendRead]
  refine le_trans ?_ (xorSuccessProbOn_mono _ _ read y (G := fun _ S => S = T.verts C)
    fun S hS => ?_)
  · rw [xorSuccessProbOn_simToXor, successProbOn, goodProb_eq]
    exact Host.maskedFinder_prob (T := T) (H := H) hE A t hA hC hu
  · rw [hS, readCopy_verts hC hu]
    exact hG

/-! ## Masked inputs -/

variable (T)

/-- **The slot mask** `s`: a slot kept by `s` is read from the oracle, the others as zero. -/
def slotMask (s : ι → Bool) (i : ι) : Option ι := if s i then some i else none

theorem padRead_slotMask (s x : ι → Bool) : padRead (slotMask s) x = fun i => x i && s i := by
  funext i
  unfold padRead slotMask
  by_cases h : s i <;> simp [h]

variable {T}

theorem present_padRead_slotMask {s x : ι → Bool} {C : Finset ι} :
    Present C (padRead (slotMask s) x) ↔ Present C x ∧ Present C s := by
  rw [padRead_slotMask]
  simp only [Present, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 i hi, h2 i hi⟩

/-- **The masked edge finder's average success**: if `F` contains every copy of `H` kept by `s`,
the masked edge finder outputs a certificate of `F` all of whose bits are one with average
probability, under the product law at density `p`, at least `(9/4)·4^{−v}` times the probability
that exactly one copy is one on the input and kept by `s`. -/
theorem le_avgXorSuccessProb_edgeFinder (hE : H.edgeFinset.Nonempty) (A : QAlg ι Bool Bool X)
    (t : ℕ) (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    (s : ι → Bool) (F : Finset (Finset ι))
    (hF : ∀ C ∈ T.slotCopies H, Present C s → C ∈ F) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V * ∑ x : ι → Bool, bernMass p x *
        (if bothCount (T.slotCopies H) x s = 1 then (1 : ℝ) else 0)
      ≤ (FinDist.bern p hp0 hp1).avgXorSuccessProb ((edgeFinder T H A t).restrictIdx
          (slotMask s)) (edgeQueries (Fintype.card V) t) (fun x => x) (Found F) := by
  rw [FinDist.avgXorSuccessProb, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [FinDist.bern_mass]
  by_cases h1 : bothCount (T.slotCopies H) x s = 1
  · rw [ite_eq_left h1, mul_one, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (bernMass_nonneg hp0 hp1 x)
    rw [xorSuccessProbOn_restrictIdx]
    obtain ⟨C, hC⟩ := card_eq_one.1 h1
    have hCm : C ∈ (T.slotCopies H).filter fun C => Present C x ∧ Present C s :=
      hC ▸ mem_singleton_self C
    rw [mem_filter] at hCm
    have hu : UniqueCopy T H C (padRead (slotMask s) x) := by
      intro C' hC'
      rw [present_padRead_slotMask]
      constructor
      · intro hP
        have : C' ∈ (T.slotCopies H).filter fun C => Present C x ∧ Present C s :=
          mem_filter.2 ⟨hC', hP⟩
        rw [hC] at this
        exact mem_singleton.1 this
      · rintro rfl
        exact hCm.2
    exact edgeFinder_spec hE A t hA (fun x => padRead (slotMask s) x) (Found F) x hCm.1 hu
      ⟨hF C hCm.1 hCm.2.2, hCm.2.1⟩
  · rw [ite_eq_right h1, mul_zero, mul_zero]
    exact mul_nonneg (bernMass_nonneg hp0 hp1 x) (xorSuccessProbOn_nonneg _ _ _ _ _)

end EdgeFinder

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
