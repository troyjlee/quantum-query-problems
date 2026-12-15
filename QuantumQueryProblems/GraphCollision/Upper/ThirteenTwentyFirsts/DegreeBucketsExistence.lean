import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsBasic

set_option linter.style.header false

/-!
# Constructing the dense degree partition

Assign each high row a dyadic group so that its degree lies between
m/(2ag) and m/(ag), using g = 1 for all degrees above m/a.
The cutoff for high rows ensures every group in use has scale at least one.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

namespace DegreeBuckets

private theorem dyadic {x d : ℝ} (hx : 0 < x) (hd : d < x * 2 ^ L) :
    ∃ i : ℕ, i ≤ L ∧ d < x * (2 ^ i * 2) ∧ (i = 0 ∨ x * 2 ^ i ≤ d) := by
  induction L with
  | zero =>
    refine ⟨0,le_rfl,?_,.inl rfl⟩
    rw [pow_zero] at hd ⊢
    linarith
  | succ L ih =>
    rcases lt_or_ge d (x * 2 ^ L) with h | h
    · obtain ⟨i,hi,h₁,h₂⟩ := ih h
      exact ⟨i,hi.trans (Nat.le_succ _),h₁,h₂⟩
    · rw [pow_succ] at hd
      exact ⟨L,Nat.le_succ _,hd,.inr h⟩

private theorem kept_of_high {a x g : ℝ} (ha : 0 < a) (hs : 0 < s)
    (ht : 0 < t) (hg : 0 < g) (hx : t ^ 2 / (a * s ^ 2) < x)
    (h : x * g ≤ m / a) : 1 ≤ ActiveVolume.scale m s t g := by
  unfold ActiveVolume.scale
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  calc
    _ ≤ x * (a * s ^ 2) * g :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hx).le hg.le
    _ = s ^ 2 * (x * g * a) := by ring
    _ ≤ s ^ 2 * m := mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp h) (sq_nonneg _)

omit [DecidableEq V] in
theorem exists_buckets (o : Overhead (Fintype.card V) P ε 400 L l)
    (c : Context G A B k P m s q t) (dense : ActiveVolume.Scale A.card B.card m s t) :
    Nonempty (DegreeBuckets G A B P m s t) := by
  have ha := dense.ha
  have ht := dense.ht
  have hs := dense.hs
  have hm := dense.hm
  let cut := t ^ 2 / (A.card * s ^ 2)
  let low := A.filter (fun u => (G.degree u : ℝ) ≤ cut)
  let high := A.filter (fun u => cut < (G.degree u : ℝ))
  have hd : m / A.card < 2 ^ L := by
    calc
      _ ≤ (B.card : ℝ) := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact dense.size)
      _ ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ B)
      _ < _ := o.level
  have tags : ∀ u : V, ∃ i : ℕ, i ≤ L ∧ (u ∈ high →
      m / A.card < (G.degree u : ℝ) * (2 ^ i * 2) ∧
      (i = 0 ∨ (G.degree u : ℝ) * 2 ^ i ≤ m / A.card)) := by
    intro u
    by_cases hu : u ∈ high
    · have hdeg : 0 < (G.degree u : ℝ) :=
        lt_trans (by unfold cut; positivity) (mem_filter.mp hu).2
      have hn : 0 < G.degree u := by exact_mod_cast hdeg
      have h1 : 1 ≤ (G.degree u : ℝ) := by exact_mod_cast hn
      obtain ⟨i,hi,hi'⟩ := dyadic hdeg (hd.trans_le (le_mul_of_one_le_left (by positivity) h1))
      exact ⟨i,hi,fun _ => hi'⟩
    exact ⟨0,Nat.zero_le _,fun h => (hu h).elim⟩
  choose tag htag using tags
  let idx := high.image tag
  let rows := fun i => high.filter (fun u => tag u = i)
  refine ⟨⟨c.sides,by linarith [o.large],low,idx,rows,fun i => 2 ^ i,
    ?_,?_,?_,?_,filter_subset _ _,?_,?_,?_,?_,?_,?_⟩⟩
  · have hsub : idx ⊆ range (L + 1) := by
      intro i hi
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (htag u).1)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by simpa using o.levels)
  · intro u hu
    rcases le_or_gt (G.degree u : ℝ) cut with h | h
    · exact .inl (mem_filter.mpr ⟨hu,h⟩)
    have hhigh : u ∈ high := mem_filter.mpr ⟨hu,h⟩
    exact .inr ⟨tag u,mem_image_of_mem tag hhigh,mem_filter.mpr ⟨hhigh,rfl⟩⟩
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro i _ u hu
    exact (mem_filter.mp (mem_filter.mp hu).1).1
  · intro i _
    exact disjoint_left.mpr fun _ hl hh =>
      not_lt.mpr (mem_filter.mp hl).2 (mem_filter.mp (mem_filter.mp hh).1).2
  · exact fun _ hu => (mem_filter.mp hu).2
  · exact fun _ _ => one_le_pow₀ (by norm_num)
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    rcases ((htag u).2 hu).2 with h | h
    · rw [h, pow_zero,ActiveVolume.scale, mul_one, ← mul_div_assoc,
        le_div_iff₀ (by positivity),one_mul]
      exact dense.rows
    exact kept_of_high ha hs ht (by positivity) (mem_filter.mp hu).2 h
  · intro i _ u hu
    obtain ⟨hh,rfl⟩ := mem_filter.mp hu
    rcases ((htag u).2 hh).2 with h | h
    · rw [h,pow_zero,mul_one]
      exact c.degrees.row u (mem_filter.mp hh).1
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) o.one)
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl) ((le_div_iff₀ ha).mp h)
  · intro i _ u hu
    obtain ⟨hh,rfl⟩ := mem_filter.mp hu
    rw [div_le_iff₀ (by positivity)]
    exact ((div_lt_iff₀ ha).mp ((htag u).2 hh).1).le.trans (by ring_nf; exact le_rfl)

end DegreeBuckets

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
