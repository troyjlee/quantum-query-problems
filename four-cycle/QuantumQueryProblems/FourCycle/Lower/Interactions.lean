import QuantumQueryProblems.FourCycle.Lower.Distributions
import QuantumQueryComplexity.Quantum.Records.CommonBlock

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Degrees, the degree tail and interaction counts

The vertices of `K_{n,n}` are the rows `inl u` and the columns `inr v` (`Vert n`). The **star**
`B_w` of a vertex is the set of its `n` possible edges (`star w`), and `deg_x(w)` is the number of
edges of `B_w` present in `x` (`degIn x w`). The degree threshold is `D = ⌈4np⌉` (`dThr n q`).

* **Degree tail.** Under the product law, `ν(deg_x(w) ≥ 4np) ≤ exp(−c₀ np)` with
  `c₀ = 4 log 4 − 3 ≥ 1` (`prior_probOf_degIn_ge`, `one_le_cTail`): Markov's inequality for
  `4^{deg_x(w)}`, whose mean is `(1 + 3p)^n ≤ e^{3np}`. By domination (the library's
  `CondBern.probOf_le_prior`) and a union bound over the `2n` vertices,
  `b := μ(max_w deg_x(w) > D) ≤ 2n exp(−c₀ np)` (`negDist_probOf_maxDegIn_gt`).
* **Interaction counts** (the paper's Lemma `lem:interact`), stated against the library's
  `CondBern.Interact` and `CondBern.blockInteract` for the rectangle law `negCB n q`:
  - if every vertex has degree at most `D` in `x`, a coordinate `i = (u, v)` interacts with at
    most `3D²` coordinates (`card_interact_le`): at most `D²` in its row (each needs a present
    two-edge path `v – a – v'` with `a ≠ u`), `D²` in its column, and `D²` disjoint from it (each
    `(u', v')` needs `(u', v)` and `(u, v')` present);
  - if the graph **outside** the star `B_w` (`outStar w x`) has all degrees at most `D`, a
    coordinate `i ∈ B_w` interacts with at most `D²` other coordinates of `B_w`
    (`blockInteract_star_le`). The two-edge paths lie outside `B_w`, so the bound holds for every
    setting of the coordinates of `B_w`, and the event depends only on the coordinates outside
    `B_w` (`outStar_congr`).
* **Four-star weights.** `h_C(j) = |V(j) ∩ V(C)|` (`hC`), where `V(C)` is the set of the four
  vertices of the rectangle `C` (`rectVerts C`). Each weight is at most `2` (`hC_le_two`), they
  sum to `4n` (`sum_hC`), and the weight of the coordinates interacting with `i` is at most `6D²`
  under the degree bound (`sum_hC_interact_le`).

## Main definitions

* `Vert`, `star`, `degIn`, `maxDegIn`, `dThr`, `cTail`, `outStar`, `rectVerts`, `hC`.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset

variable {n : ℕ}

/-! ## Vertices, stars and degrees -/

/-- **The vertices of `K_{n,n}`**: the rows `inl u` and the columns `inr v`. -/
abbrev Vert (n : ℕ) : Type := Fin n ⊕ Fin n

/-- **The star** `B_w`: the `n` possible edges at the vertex `w`. -/
def star : Vert n → Finset (Fin n × Fin n)
  | .inl u => univ.filter fun e => e.1 = u
  | .inr v => univ.filter fun e => e.2 = v

@[simp] theorem mem_star_inl {u : Fin n} {e : Fin n × Fin n} :
    e ∈ star (.inl u : Vert n) ↔ e.1 = u := by
  simp [star]

@[simp] theorem mem_star_inr {v : Fin n} {e : Fin n × Fin n} :
    e ∈ star (.inr v : Vert n) ↔ e.2 = v := by
  simp [star]

/-- `|B_w| = n`. -/
theorem card_star (w : Vert n) : #(star w) = n := by
  rcases w with u | v
  · have h : star (.inl u : Vert n) = {u} ×ˢ univ := by
      ext ⟨a, b⟩
      rw [mem_star_inl, mem_product, mem_singleton]
      simp
    rw [h, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
  · have h : star (.inr v : Vert n) = univ ×ˢ {v} := by
      ext ⟨a, b⟩
      rw [mem_star_inr, mem_product, mem_singleton]
      simp
    rw [h, card_product, card_singleton, card_univ, Fintype.card_fin, mul_one]

/-- **The sampled degree** `deg_x(w)`: the number of edges at `w` present in `x`. -/
def degIn (x : Fin n × Fin n → Bool) (w : Vert n) : ℕ := #((star w).filter fun e => x e = true)

/-- **The maximum sampled degree** `max_w deg_x(w)`. -/
def maxDegIn (x : Fin n × Fin n → Bool) : ℕ := univ.sup (degIn x)

theorem degIn_le_maxDegIn (x : Fin n × Fin n → Bool) (w : Vert n) : degIn x w ≤ maxDegIn x :=
  le_sup (f := degIn x) (mem_univ w)

/-- The columns adjacent to the row `u` in `x`. -/
private def rowNbrs (x : Fin n × Fin n → Bool) (u : Fin n) : Finset (Fin n) :=
  univ.filter fun v => x (u, v) = true

/-- The rows adjacent to the column `v` in `x`. -/
private def colNbrs (x : Fin n × Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => x (u, v) = true

private lemma card_rowNbrs (x : Fin n × Fin n → Bool) (u : Fin n) :
    #(rowNbrs x u) = degIn x (.inl u) := by
  refine card_nbij' (fun v => (u, v)) Prod.snd ?_ ?_ ?_ ?_
  · intro v hv
    simpa [rowNbrs, degIn] using hv
  · rintro ⟨a, b⟩ he
    simp only [coe_filter, mem_star_inl, Set.mem_ofPred_eq] at he
    obtain ⟨rfl, h⟩ := he
    simpa [rowNbrs] using h
  · intro v _
    rfl
  · rintro ⟨a, b⟩ he
    simp only [coe_filter, mem_star_inl, Set.mem_ofPred_eq] at he
    rw [he.1]

private lemma card_colNbrs (x : Fin n × Fin n → Bool) (v : Fin n) :
    #(colNbrs x v) = degIn x (.inr v) := by
  refine card_nbij' (fun u => (u, v)) Prod.fst ?_ ?_ ?_ ?_
  · intro u hu
    simpa [colNbrs, degIn] using hu
  · rintro ⟨a, b⟩ he
    simp only [coe_filter, mem_star_inr, Set.mem_ofPred_eq] at he
    obtain ⟨rfl, h⟩ := he
    simpa [colNbrs] using h
  · intro u _
    rfl
  · rintro ⟨a, b⟩ he
    simp only [coe_filter, mem_star_inr, Set.mem_ofPred_eq] at he
    rw [he.1]

/-! ## The degree tail -/

/-- **The degree threshold** `D = ⌈4np⌉`. -/
noncomputable def dThr (n : ℕ) (q : Density) : ℕ := ⌈4 * (n : ℝ) * q.p⌉₊

/-- **The tail exponent** `c₀ = 4 log 4 − 3`. -/
noncomputable def cTail : ℝ := 4 * Real.log 4 - 3

/-- `c₀ ≥ 1`, since `log 4 = 2 log 2 ≥ 1`. -/
theorem one_le_cTail : 1 ≤ cTail := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h2
  unfold cTail
  rw [h4]
  linarith

section Tail

variable (q : Density)

/-- The prior mass is the product Bernoulli mass. -/
private lemma prior_mass_eq (x : Fin n × Fin n → Bool) : (prior n q).mass x = bernMass q.p x :=
  rfl

/-- `4^{deg_x(w)}` as a product over the coordinates. -/
private lemma four_pow_degIn (x : Fin n × Fin n → Bool) (w : Vert n) :
    (4 : ℝ) ^ degIn x w = ∏ i, if i ∈ star w ∧ x i = true then 4 else 1 := by
  rw [← prod_filter, prod_const, degIn]
  congr 2
  ext i
  simp

/-- **The exponential moment** `E_ν 4^{deg_x(w)} = (1 + 3p)^n`. -/
private lemma sum_bernMass_mul_four_pow (w : Vert n) :
    ∑ x : Fin n × Fin n → Bool, bernMass q.p x * (4 : ℝ) ^ degIn x w = (1 + 3 * q.p) ^ n := by
  have h : ∀ x : Fin n × Fin n → Bool, bernMass q.p x * (4 : ℝ) ^ degIn x w
      = ∏ i, (if x i then q.p else 1 - q.p) * (if i ∈ star w ∧ x i = true then 4 else 1) := by
    intro x
    rw [prod_mul_distrib, bernMass, four_pow_degIn]
  have h2 : ∀ i, (∑ b : Bool, (if b then q.p else 1 - q.p) *
      (if i ∈ star w ∧ b = true then 4 else 1)) = if i ∈ star w then 1 + 3 * q.p else 1 := by
    intro i
    by_cases hi : i ∈ star w
    · simp [hi]
      ring
    · simp [hi]
  rw [sum_congr rfl fun x _ => h x, ← Fintype.prod_sum
    (fun i (b : Bool) => (if b then q.p else 1 - q.p) *
      (if i ∈ star w ∧ b = true then 4 else 1)),
    prod_congr rfl fun i _ => h2 i, prod_ite_mem, univ_inter, prod_const, card_star]

/-- The union bound. -/
private lemma probOf_le_sum {Ω J : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (N : Finset J) (E : J → Ω → Prop) [∀ j, DecidablePred (E j)] {s : Ω → Prop}
    [DecidablePred s] (hs : ∀ ω, s ω → ∃ j ∈ N, E j ω) :
    ρ.probOf s ≤ ∑ j ∈ N, ρ.probOf (E j) := by
  unfold FinDist.probOf
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hnn : ∀ j ∈ N, 0 ≤ if E j ω then ρ.mass ω else 0 := fun j _ => by
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]
  split_ifs with h
  · obtain ⟨j, hj, hE⟩ := hs ω h
    calc ρ.mass ω = if E j ω then ρ.mass ω else 0 := (ite_eq_left hE).symm
      _ ≤ _ := single_le_sum hnn hj
  · exact sum_nonneg hnn

/-- **The exponential-moment bound**: under the product law,
`ν(deg_x(w) ≥ 4np) ≤ exp(−c₀ np)`. -/
theorem prior_probOf_degIn_ge (w : Vert n) :
    (prior n q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ degIn x w)
      ≤ Real.exp (-(cTail * n * q.p)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hpt : ∀ x : Fin n × Fin n → Bool,
      (if 4 * (n : ℝ) * q.p ≤ degIn x w then (prior n q).mass x else 0)
        ≤ bernMass q.p x * (4 : ℝ) ^ degIn x w *
          Real.exp (-(Real.log 4 * (4 * n * q.p))) := by
    intro x
    have hb := bernMass_nonneg q.pos.le (by linarith [q.le_half]) x
    split_ifs with hx
    · rw [prior_mass_eq, mul_assoc]
      refine le_mul_of_one_le_right hb ?_
      have h4 : (4 : ℝ) ^ degIn x w = Real.exp (degIn x w * Real.log 4) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h4, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  calc (prior n q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ degIn x w)
      ≤ ∑ x : Fin n × Fin n → Bool, bernMass q.p x * (4 : ℝ) ^ degIn x w *
          Real.exp (-(Real.log 4 * (4 * n * q.p))) := sum_le_sum fun x _ => hpt x
    _ = (1 + 3 * q.p) ^ n * Real.exp (-(Real.log 4 * (4 * n * q.p))) := by
      rw [← sum_mul, sum_bernMass_mul_four_pow]
    _ ≤ Real.exp (3 * q.p) ^ n * Real.exp (-(Real.log 4 * (4 * n * q.p))) := by
      gcongr
      · have := q.pos
        positivity
      · linarith [Real.add_one_le_exp (3 * q.p)]
    _ = Real.exp (-(cTail * n * q.p)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, cTail]
      congr 1
      ring

/-- **The degree tail**: `b = μ(max_w deg_x(w) > D) ≤ 2n exp(−c₀ np)`. -/
theorem negDist_probOf_maxDegIn_gt :
    (negDist n q).probOf (fun x => dThr n q < maxDegIn x)
      ≤ 2 * n * Real.exp (-(cTail * n * q.p)) := by
  have hs : ∀ x, dThr n q < maxDegIn x →
      ∃ w ∈ (univ : Finset (Vert n)), 4 * (n : ℝ) * q.p ≤ degIn x w := by
    intro x hx
    obtain ⟨w, -, hw⟩ := Finset.lt_sup_iff.mp hx
    refine ⟨w, mem_univ _, ?_⟩
    calc 4 * (n : ℝ) * q.p ≤ dThr n q := Nat.le_ceil _
      _ ≤ degIn x w := by exact_mod_cast hw.le
  have hup : ∀ w : Vert n,
      IsUpperSet {x : Fin n × Fin n → Bool | 4 * (n : ℝ) * q.p ≤ degIn x w} := by
    intro w a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine le_trans ha ?_
    refine Nat.cast_le.mpr (card_le_card fun i hi => ?_)
    simp only [mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have := hab i
    rw [hi.2] at this
    exact top_le_iff.mp this
  calc (negDist n q).probOf (fun x => dThr n q < maxDegIn x)
      ≤ ∑ w : Vert n, (negDist n q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ degIn x w) :=
        probOf_le_sum _ univ (fun w x => 4 * (n : ℝ) * q.p ≤ degIn x w) hs
    _ ≤ ∑ _w : Vert n, Real.exp (-(cTail * n * q.p)) := by
      refine sum_le_sum fun w _ => ?_
      exact ((negCB n q).probOf_le_prior _ (hup w)).trans (prior_probOf_degIn_ge q w)
    _ = 2 * n * Real.exp (-(cTail * n * q.p)) := by
      rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end Tail

/-! ## Interaction counts -/

section Interactions

variable (q : Density)

/-- A coordinate `j` in the row of `i` interacting with `i` closes a rectangle through a present
two-edge path `i.2 – a – j.2` with `a ≠ i.1`. -/
private lemma interact_row {i j : Fin n × Fin n} {x : Fin n × Fin n → Bool}
    (h : (negCB n q).Interact i j x) (h1 : j.1 = i.1) :
    ∃ a, a ≠ i.1 ∧ x (a, i.2) = true ∧ x (a, j.2) = true := by
  obtain ⟨C, hi, hj, hall⟩ := (interact_negCB_iff n q i j x).mp h
  rw [Rect.mem_edges] at hi hj
  obtain ⟨a, ha, hrows⟩ := Pair.exists_eq_insert C.1 hi.1
  have haC : a ∈ C.rows := by
    change a ∈ C.1.1
    rw [hrows]
    simp
  refine ⟨a, ha, hall _ (Rect.mem_edges.mpr ⟨haC, hi.2⟩) ?_ ?_,
    hall _ (Rect.mem_edges.mpr ⟨haC, hj.2⟩) ?_ ?_⟩
  · exact fun h => ha (congrArg Prod.fst h)
  · exact fun h => ha ((congrArg Prod.fst h).trans h1)
  · exact fun h => ha (congrArg Prod.fst h)
  · exact fun h => ha ((congrArg Prod.fst h).trans h1)

/-- A coordinate `j` in the column of `i` interacting with `i` closes a rectangle through a
present two-edge path `i.1 – c – j.1` with `c ≠ i.2`. -/
private lemma interact_col {i j : Fin n × Fin n} {x : Fin n × Fin n → Bool}
    (h : (negCB n q).Interact i j x) (h2 : j.2 = i.2) :
    ∃ c, c ≠ i.2 ∧ x (i.1, c) = true ∧ x (j.1, c) = true := by
  obtain ⟨C, hi, hj, hall⟩ := (interact_negCB_iff n q i j x).mp h
  rw [Rect.mem_edges] at hi hj
  obtain ⟨c, hc, hcols⟩ := Pair.exists_eq_insert C.2 hi.2
  have hcC : c ∈ C.cols := by
    change c ∈ C.2.1
    rw [hcols]
    simp
  refine ⟨c, hc, hall _ (Rect.mem_edges.mpr ⟨hi.1, hcC⟩) ?_ ?_,
    hall _ (Rect.mem_edges.mpr ⟨hj.1, hcC⟩) ?_ ?_⟩
  · exact fun h => hc (congrArg Prod.snd h)
  · exact fun h => hc ((congrArg Prod.snd h).trans h2)
  · exact fun h => hc (congrArg Prod.snd h)
  · exact fun h => hc ((congrArg Prod.snd h).trans h2)

/-- A coordinate `j` disjoint from `i` interacting with `i` needs the two edges `(j.1, i.2)` and
`(i.1, j.2)` present. -/
private lemma interact_opp {i j : Fin n × Fin n} {x : Fin n × Fin n → Bool}
    (h : (negCB n q).Interact i j x) (h1 : j.1 ≠ i.1) (h2 : j.2 ≠ i.2) :
    x (j.1, i.2) = true ∧ x (i.1, j.2) = true := by
  obtain ⟨C, hi, hj, hall⟩ := (interact_negCB_iff n q i j x).mp h
  rw [Rect.mem_edges] at hi hj
  refine ⟨hall _ (Rect.mem_edges.mpr ⟨hj.1, hi.2⟩) ?_ ?_,
    hall _ (Rect.mem_edges.mpr ⟨hi.1, hj.2⟩) ?_ ?_⟩
  · exact fun h => h1 (Prod.ext_iff.mp h).1
  · exact fun h => h2 (Prod.ext_iff.mp h).2.symm
  · exact fun h => h2 (Prod.ext_iff.mp h).2
  · exact fun h => h1 (Prod.ext_iff.mp h).1.symm

private lemma degIn_le {y : Fin n × Fin n → Bool} {D : ℕ} (hD : maxDegIn y ≤ D) (w : Vert n) :
    degIn y w ≤ D :=
  (degIn_le_maxDegIn y w).trans hD

/-- **Row count.** The coordinates of the row of `i` interacting with `i` in `x` number at most
`D²`, if some `y` that keeps the edges of `x` off that row has all degrees at most `D`. -/
private lemma card_interact_row_le {i : Fin n × Fin n} {x y : Fin n × Fin n → Bool} {D : ℕ}
    (hy : ∀ k, x k = true → k.1 ≠ i.1 → y k = true) (hD : maxDegIn y ≤ D)
    (S : Finset (Fin n × Fin n)) (hS : ∀ j ∈ S, j.1 = i.1 ∧ (negCB n q).Interact i j x) :
    #S ≤ D ^ 2 := by
  calc #S ≤ #((colNbrs y i.2).biUnion (rowNbrs y)) := by
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro j hj
          obtain ⟨h1, hint⟩ := hS j hj
          obtain ⟨a, ha, ha1, ha2⟩ := interact_row q hint h1
          rw [mem_coe, mem_biUnion]
          refine ⟨a, ?_, ?_⟩
          · simpa [colNbrs] using hy _ ha1 ha
          · simpa [rowNbrs] using hy _ ha2 ha
        · intro j hj j' hj' h
          exact Prod.ext ((hS j hj).1.trans (hS j' hj').1.symm) h
    _ ≤ ∑ a ∈ colNbrs y i.2, #(rowNbrs y a) := card_biUnion_le
    _ ≤ ∑ _a ∈ colNbrs y i.2, D := sum_le_sum fun a _ => by
        rw [card_rowNbrs]
        exact degIn_le hD _
    _ = #(colNbrs y i.2) * D := by rw [sum_const, smul_eq_mul]
    _ ≤ D * D := Nat.mul_le_mul_right _ (by rw [card_colNbrs]; exact degIn_le hD _)
    _ = D ^ 2 := (sq D).symm

/-- **Column count**, the transpose of `card_interact_row_le`. -/
private lemma card_interact_col_le {i : Fin n × Fin n} {x y : Fin n × Fin n → Bool} {D : ℕ}
    (hy : ∀ k, x k = true → k.2 ≠ i.2 → y k = true) (hD : maxDegIn y ≤ D)
    (S : Finset (Fin n × Fin n)) (hS : ∀ j ∈ S, j.2 = i.2 ∧ (negCB n q).Interact i j x) :
    #S ≤ D ^ 2 := by
  calc #S ≤ #((rowNbrs y i.1).biUnion (colNbrs y)) := by
        refine card_le_card_of_injOn Prod.fst ?_ ?_
        · intro j hj
          obtain ⟨h2, hint⟩ := hS j hj
          obtain ⟨c, hc, hc1, hc2⟩ := interact_col q hint h2
          rw [mem_coe, mem_biUnion]
          refine ⟨c, ?_, ?_⟩
          · simpa [rowNbrs] using hy _ hc1 hc
          · simpa [colNbrs] using hy _ hc2 hc
        · intro j hj j' hj' h
          exact Prod.ext h ((hS j hj).1.trans (hS j' hj').1.symm)
    _ ≤ ∑ c ∈ rowNbrs y i.1, #(colNbrs y c) := card_biUnion_le
    _ ≤ ∑ _c ∈ rowNbrs y i.1, D := sum_le_sum fun c _ => by
        rw [card_colNbrs]
        exact degIn_le hD _
    _ = #(rowNbrs y i.1) * D := by rw [sum_const, smul_eq_mul]
    _ ≤ D * D := Nat.mul_le_mul_right _ (by rw [card_rowNbrs]; exact degIn_le hD _)
    _ = D ^ 2 := (sq D).symm

/-- **Disjoint count.** The coordinates disjoint from `i` interacting with `i` number at most
`deg(i.2) deg(i.1) ≤ D²`. -/
private lemma card_interact_opp_le {i : Fin n × Fin n} {x : Fin n × Fin n → Bool} {D : ℕ}
    (hD : maxDegIn x ≤ D) (S : Finset (Fin n × Fin n))
    (hS : ∀ j ∈ S, j.1 ≠ i.1 ∧ j.2 ≠ i.2 ∧ (negCB n q).Interact i j x) :
    #S ≤ D ^ 2 := by
  calc #S ≤ #(colNbrs x i.2 ×ˢ rowNbrs x i.1) := card_le_card fun j hj => by
        obtain ⟨h1, h2, hint⟩ := hS j hj
        obtain ⟨ha, hb⟩ := interact_opp q hint h1 h2
        rw [mem_product]
        exact ⟨by simpa [colNbrs] using ha, by simpa [rowNbrs] using hb⟩
    _ = #(colNbrs x i.2) * #(rowNbrs x i.1) := card_product _ _
    _ ≤ D * D := Nat.mul_le_mul (by rw [card_colNbrs]; exact degIn_le hD _)
        (by rw [card_rowNbrs]; exact degIn_le hD _)
    _ = D ^ 2 := (sq D).symm

/-- **Interaction counts on the whole graph** (Lemma `lem:interact`, first part). If every vertex
has degree at most `D` in `x`, a coordinate `i` interacts with at most `3D²` other coordinates:
`D²` in its row, `D²` in its column and `D²` disjoint from it. -/
theorem card_interact_le {x : Fin n × Fin n → Bool} {D : ℕ} (hx : maxDegIn x ≤ D)
    (i : Fin n × Fin n) :
    #((univ.erase i).filter fun j => (negCB n q).Interact i j x) ≤ 3 * D ^ 2 := by
  set S := (univ.erase i).filter fun j => (negCB n q).Interact i j x
  have hint : ∀ j ∈ S, (negCB n q).Interact i j x := fun j hj => (mem_filter.mp hj).2
  have hR := card_interact_row_le q (fun _ h _ => h) hx (S.filter fun j => j.1 = i.1)
    fun j hj => ⟨(mem_filter.mp hj).2, hint j (mem_filter.mp hj).1⟩
  have hC := card_interact_col_le q (fun _ h _ => h) hx (S.filter fun j => j.2 = i.2)
    fun j hj => ⟨(mem_filter.mp hj).2, hint j (mem_filter.mp hj).1⟩
  have hO := card_interact_opp_le q hx (S.filter fun j => j.1 ≠ i.1 ∧ j.2 ≠ i.2)
    fun j hj => ⟨(mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2, hint j (mem_filter.mp hj).1⟩
  have hsub : S ⊆ (S.filter fun j => j.1 = i.1) ∪ (S.filter fun j => j.2 = i.2) ∪
      S.filter fun j => j.1 ≠ i.1 ∧ j.2 ≠ i.2 := by
    intro j hj
    by_cases h1 : j.1 = i.1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj, h1⟩))
    by_cases h2 : j.2 = i.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj, h2⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hj, h1, h2⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((S.filter fun j => j.1 = i.1) ∪ (S.filter fun j => j.2 = i.2))
    (S.filter fun j => j.1 ≠ i.1 ∧ j.2 ≠ i.2)
  have h3 := card_union_le (S.filter fun j => j.1 = i.1) (S.filter fun j => j.2 = i.2)
  omega

/-- `x` with the edges of the star `B_w` erased: **the graph outside the star**. -/
def outStar (w : Vert n) (x : Fin n × Fin n → Bool) : Fin n × Fin n → Bool :=
  fun k => if k ∈ star w then false else x k

/-- The graph outside `B_w` depends only on the coordinates outside `B_w`. -/
theorem outStar_congr {w : Vert n} {x y : Fin n × Fin n → Bool} (h : ∀ k ∉ star w, x k = y k) :
    outStar w x = outStar w y := by
  funext k
  unfold outStar
  split_ifs with hk
  · rfl
  · exact h k hk

/-- Erasing a star does not increase degrees. -/
theorem maxDegIn_outStar_le (w : Vert n) (x : Fin n × Fin n → Bool) :
    maxDegIn (outStar w x) ≤ maxDegIn x := by
  refine sup_mono_fun fun v _ => card_le_card fun k hk => ?_
  rw [mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have h := hk.2
  unfold outStar at h
  split_ifs at h
  exact h

/-- **Interaction counts inside a star** (Lemma `lem:interact`, second part). If the graph
outside the star `B_w` has all degrees at most `D`, a coordinate `i ∈ B_w` interacts with at most
`D²` other coordinates of `B_w`. This holds for every setting of the coordinates of `B_w`: the
hypothesis does not depend on them (`outStar_congr`). -/
theorem blockInteract_star_le {w : Vert n} {i : Fin n × Fin n} (hi : i ∈ star w)
    {x : Fin n × Fin n → Bool} {D : ℕ} (hx : maxDegIn (outStar w x) ≤ D) :
    (negCB n q).blockInteract (star w) i x ≤ (D : ℝ) ^ 2 := by
  unfold CondBern.blockInteract
  rw [sum_boole]
  rcases w with u | v
  · rw [mem_star_inl] at hi
    have h := card_interact_row_le q (y := outStar (.inl u) x)
      (fun k hk hku => by
        have hk' : k ∉ star (.inl u : Vert n) := by rw [mem_star_inl, ← hi]; exact hku
        simp only [outStar, hk', ite_false]
        exact hk) hx
      (((star (.inl u)).erase i).filter fun j => (negCB n q).Interact i j x)
      fun j hj => by
        rw [mem_filter, mem_erase, mem_star_inl] at hj
        exact ⟨hj.1.2.trans hi.symm, hj.2⟩
    exact_mod_cast h
  · rw [mem_star_inr] at hi
    have h := card_interact_col_le q (y := outStar (.inr v) x)
      (fun k hk hkv => by
        have hk' : k ∉ star (.inr v : Vert n) := by rw [mem_star_inr, ← hi]; exact hkv
        simp only [outStar, hk', ite_false]
        exact hk) hx
      (((star (.inr v)).erase i).filter fun j => (negCB n q).Interact i j x)
      fun j hj => by
        rw [mem_filter, mem_erase, mem_star_inr] at hj
        exact ⟨hj.1.2.trans hi.symm, hj.2⟩
    exact_mod_cast h

end Interactions

/-! ## Four-star weights -/

/-- **The four vertices** `V(C)` of a rectangle: its two rows and its two columns. -/
def rectVerts (C : Rect (Fin n) (Fin n)) : Finset (Vert n) := C.rows.disjSum C.cols

theorem card_rectVerts (C : Rect (Fin n) (Fin n)) : #(rectVerts C) = 4 := by
  rw [rectVerts, card_disjSum, C.1.2, C.2.2]

/-- **The weight** `h_C(j) = |V(j) ∩ V(C)|`: the number of endpoints of the edge `j` among the
four vertices of `C`, that is, the number of the four stars of `C` containing `j`. -/
def hC (C : Rect (Fin n) (Fin n)) (j : Fin n × Fin n) : ℝ :=
  #((rectVerts C).filter fun w => j ∈ star w)

theorem hC_nonneg (C : Rect (Fin n) (Fin n)) (j : Fin n × Fin n) : 0 ≤ hC C j := Nat.cast_nonneg _

/-- `h_C(j)` counts the endpoints of `j` among the rows and the columns of `C`. -/
theorem hC_eq (C : Rect (Fin n) (Fin n)) (j : Fin n × Fin n) :
    hC C j = (if j.1 ∈ C.rows then 1 else 0) + (if j.2 ∈ C.cols then 1 else 0) := by
  rw [hC, card_filter, rectVerts, sum_disjSum]
  simp only [mem_star_inl, mem_star_inr, sum_ite_eq]
  push_cast
  rfl

/-- `h_C(j) ≤ 2`. -/
theorem hC_le_two (C : Rect (Fin n) (Fin n)) (j : Fin n × Fin n) : hC C j ≤ 2 := by
  rw [hC_eq]
  split_ifs <;> norm_num

/-- `∑_j h_C(j) = 4n`: each of the four stars of `C` has `n` edges. -/
theorem sum_hC (C : Rect (Fin n) (Fin n)) : ∑ j, hC C j = 4 * n := by
  have h : ∀ j, hC C j = ∑ w ∈ rectVerts C, if j ∈ star w then (1 : ℝ) else 0 := fun j => by
    rw [hC, sum_boole]
  simp_rw [h]
  rw [sum_comm]
  have h2 : ∀ w : Vert n, ∑ j : Fin n × Fin n, (if j ∈ star w then (1 : ℝ) else 0) = n :=
    fun w => by rw [sum_boole, filter_mem_eq_inter, univ_inter, card_star]
  simp_rw [h2]
  rw [sum_const, card_rectVerts, nsmul_eq_mul]
  norm_num

/-- **The interacting weight** (for Lemma 4.6). If every vertex has degree at most `D` in `x`,
the coordinates interacting with `i` have total weight `∑_{j ≠ i} h_C(j) A_{ij}(x) ≤ 6D²`. -/
theorem sum_hC_interact_le (q : Density) {x : Fin n × Fin n → Bool} {D : ℕ}
    (hx : maxDegIn x ≤ D) (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n) :
    ∑ j ∈ univ.erase i, hC C j * (if (negCB n q).Interact i j x then 1 else 0)
      ≤ 6 * (D : ℝ) ^ 2 := by
  calc ∑ j ∈ univ.erase i, hC C j * (if (negCB n q).Interact i j x then 1 else 0)
      ≤ ∑ j ∈ univ.erase i, 2 * (if (negCB n q).Interact i j x then (1 : ℝ) else 0) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC_le_two C j)
          (by split_ifs <;> norm_num)
    _ = 2 * (#((univ.erase i).filter fun j => (negCB n q).Interact i j x) : ℝ) := by
        rw [← mul_sum, sum_boole]
    _ ≤ 2 * ((3 * D ^ 2 : ℕ) : ℝ) := by
        gcongr
        exact_mod_cast card_interact_le q hx i
    _ = 6 * (D : ℝ) ^ 2 := by
        push_cast
        ring

end QuantumQueryProblems.FourCycle
