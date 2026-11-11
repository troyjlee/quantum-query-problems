import QuantumQueryComplexity.Quantum.Walk.Approx
import QuantumQueryComplexity.Quantum.Amplitude.CoherentPrep
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option synthInstance.maxSize 3200
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The list walk of the bipartite collision test

[CGKLPZ26, Lemma 2.8 and Algorithm 12]. The graph `G` on the labels `V` has every edge between
the known sets `A` and `B`. Of the `r` marked labels of `B`, the walk keeps a list of `s`, with
repetition, and checks whether some entry has a marked neighbour in `A`.

**Configurations** (`ListConf V s`) are all triples `(y, j, z)`: a list `y : Fin s → Option V`, a
position `j : Fin s` and a scratch label `z : Option V`. The walk contract `ApproxWalkOK` is a
statement about **every** configuration, so lists with blank or unmarked entries, and dirty
scratch, are configurations like any other.

**The chain** (`listP`). From `(y, j, z)`, choose a new position `j'` uniformly, refresh the entry
at `c = j + j'` (in `Fin s`) with a uniform marked label `w` of `B`, and clear the scratch:

    P((y, j, z), (y[c ↦ w], j', none)) = 1/(s r)      for each j' and each marked w ∈ B.

This differs from the paper's chain, which refreshes a uniform position without recording it.
Recording the new position makes the update cleanly invertible on every list: `j'` stays in the
new configuration and `w` is the new entry at `c`, so nothing is left to erase. The paper's
erasure of the refresh index fails on lists with unmarked entries (§7.5 of the U1 review).
Because `c = j + j'` is symmetric in the two positions, the chain is reversible on the
configurations it reaches.
* `listπ` is uniform on the **good** configurations (`ListGood`: scratch blank, every entry a
  marked label of `B`), `1/(s r^s)` each, and zero elsewhere.
* On the good configurations the list part is the paper's chain: uniform stationary
  distribution on `(M ∩ B)^s`, absolute gap `1/s`. Every other configuration with blank scratch
  lies in a block, indexed by its entries outside `M ∩ B`, of norm at most `1 − 1/s`. A
  configuration with dirty scratch has no ideal transitions into it. So the gap `1/s` holds on
  all of `ListConf V s`, as `ApproxWalkOK` requires.

**Marked configurations** (`listMarked`). For a label `a ∈ A`, the partner `listPartner G B y a`
is the entry at the first position of `y` holding a label of `B` adjacent to `a`. A
configuration is marked when some marked `a ∈ A` has a marked partner. Hence:
* every marked configuration certifies a collision, on every configuration and every input
  (`hasCollision_of_listMarked`), so on a negative input nothing is marked;
* on good configurations, whose entries are all marked, it is the paper's check: some entry
  has a marked neighbour in `A` (`listMarked_iff_of_good`);
* the check needs, for each candidate `a`, the two marks `x a` and `x (partner)`, which the
  oracle's blank-answer swap combines into their conjunction in the query registers alone.

**The walk** (`exists_listWalk`). The routines are chosen before the input, from `A`, `B`, `s`,
the estimate `r̂` and the precision `η`. They run on a copied input `x ∘ Prod.fst` over labels
`V × E`. The extra component `E` gives the check clean scratch inside the query index register,
which `ApproxWalkOK` guarantees blank; `Realizes.reindex` charges copied labels one query each.
* setup: a uniform position and `s` clean coherent preparations of a uniform marked label of
  `B` (`exists_coherentPrep_blank`), at most `s · prepBudget b r̂ (η/s)` queries;
* update: one clean coherent preparation, at most `prepBudget b r̂ η` queries; the `B` side is
  the `A` side followed by a free swap;
* check: Grover search over the labels of `A` adjacent to the list, with a clock-randomized
  base of success at least `1/4` whenever a candidate is good, raised by Grover's π/3
  recursion to precision `η`, at most `checkLen a η` queries.

For every input with `r ≤ 2r̂` and `r̂ ≤ 2r`, the routines satisfy `ApproxWalkOK` with the chain
above, the marked set above, gap `1/s` and error `η`. If the input has a collision, the marked
configurations have stationary mass at least `s/(3r̂)` whenever `s ≤ r̂` (`listπ_marked_ge`).
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Configurations of the list walk**: a list of `s` optional labels, a position, and a scratch
label. -/
abbrev ListConf (V : Type) (s : ℕ) : Type := (Fin s → Option V) × Fin s × Option V

/-- **The refresh chain** on all configurations: from `(y, j, z)`, a uniform new position `j'`
and a uniform marked label `w` of `B` written at `j + j'`, scratch cleared. -/
noncomputable def listP (B : Finset V) (x : V → Bool) {s : ℕ} (u v : ListConf V s) : ℝ :=
  if v.2.2 = none ∧ ∃ w ∈ markedIn B x, v.1 = Function.update u.1 (u.2.1 + v.2.1) (some w)
  then 1 / ((s : ℝ) * (markedIn B x).card) else 0

/-- **The good configurations** on `x`: blank scratch and every entry a marked label of `B`. -/
def ListGood (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) : Prop :=
  u.2.2 = none ∧ ∀ i, ∃ w ∈ markedIn B x, u.1 i = some w

instance (B : Finset V) (x : V → Bool) (s : ℕ) : DecidablePred (ListGood (s := s) B x) :=
  fun u => by unfold ListGood; infer_instance

/-- **The stationary distribution**: uniform on the good configurations, `1/(s r^s)` each. -/
noncomputable def listπ (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) : ℝ :=
  if ListGood B x u then 1 / ((s : ℝ) * (markedIn B x).card ^ s) else 0

/-- **The partner of `a`** in the list `y`: the entry at the first position holding a label of
`B` adjacent to `a`, if any. -/
def listPartner (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) {s : ℕ}
    (y : Fin s → Option V) (a : V) : Option V :=
  if h : ∃ i, ∃ b ∈ B, y i = some b ∧ G.Adj b a then
    y (Fin.find (fun i => ∃ b ∈ B, y i = some b ∧ G.Adj b a) h)
  else none

/-- **Marked configurations**: some marked label of `A` has a marked partner in the list. -/
def listMarked (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (x : V → Bool) {s : ℕ}
    (u : ListConf V s) : Prop :=
  ∃ a ∈ A, x a = true ∧ ∃ b, listPartner G B u.1 a = some b ∧ x b = true

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (x : V → Bool) (s : ℕ) :
    DecidablePred (listMarked (s := s) G A B x) :=
  fun u => by unfold listMarked; infer_instance

/-- Levels of the π/3 recursion in the check, for precision `ε`:
`⌈log₃ ⌈2 ln(2/ε)/ln(4/3)⌉⌉`, so that `2 (3/4)^{3^M/2} ≤ ε`. -/
noncomputable def checkLevels (ε : ℝ) : ℕ :=
  Nat.clog 3 ⌈2 * Real.log (2 / ε) / Real.log (4 / 3)⌉₊

/-- **The check budget** on `a` candidate labels: a clock-randomized base of `⌈√a⌉ − 1`
controlled iterations of four queries, `M = checkLevels ε` levels of the π/3 recursion (each
`3·len + 4`), and the final reflection `U† S U` (`2·len + 4`). -/
noncomputable def checkLen (a : ℕ) (ε : ℝ) : ℕ :=
  2 * (3 ^ checkLevels ε * (4 * (⌈Real.sqrt a⌉₊ - 1)) + 2 * (3 ^ checkLevels ε - 1)) + 4

/-- The partner of `a`, when it exists, is an entry of the list in `B` adjacent to `a`. -/
private lemma lw_listPartner_spec (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {s : ℕ} (y : Fin s → Option V) (a b : V) (h : listPartner G B y a = some b) :
    b ∈ B ∧ G.Adj b a ∧ ∃ i, y i = some b := by
  unfold listPartner at h
  split_ifs at h with hex
  obtain ⟨b', hb'B, hb', hadj⟩ := Fin.find_spec hex
  rw [h] at hb'
  cases hb'
  exact ⟨hb'B, hadj, _, h⟩

private theorem lw_hasCollision_of_listMarked (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    (x : V → Bool) {s : ℕ} (u : ListConf V s) (h : listMarked G A B x u) : HasCollision G x := by
  obtain ⟨a, -, hxa, b, hp, hxb⟩ := h
  obtain ⟨-, hadj, -⟩ := lw_listPartner_spec G B u.1 a b hp
  exact ⟨b, a, hadj, hxb, hxa⟩

private theorem lw_listMarked_iff_of_good (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (x : V → Bool) {s : ℕ} (u : ListConf V s) (hu : ListGood B x u) :
    listMarked G A B x u ↔ ∃ a ∈ A, x a = true ∧ ∃ i b, u.1 i = some b ∧ G.Adj b a := by
  constructor
  · rintro ⟨a, ha, hxa, b, hp, -⟩
    obtain ⟨-, hadj, i, hi⟩ := lw_listPartner_spec G B u.1 a b hp
    exact ⟨a, ha, hxa, i, b, hi, hadj⟩
  · rintro ⟨a, ha, hxa, i, b, hi, hadj⟩
    have hex : ∃ i, ∃ b ∈ B, u.1 i = some b ∧ G.Adj b a := by
      obtain ⟨w, hw, hwi⟩ := hu.2 i
      rw [hi] at hwi
      cases hwi
      exact ⟨i, b, (Finset.mem_filter.mp hw).1, hi, hadj⟩
    obtain ⟨w, hw, hwi⟩ := hu.2 (Fin.find _ hex)
    refine ⟨a, ha, hxa, w, ?_, (Finset.mem_filter.mp hw).2⟩
    unfold listPartner
    rw [dite_eq_left_of_eq_true (eq_true hex), hwi]

/-- Bernoulli: `(1 - t)^s (1 + s t) ≤ 1` for `0 ≤ t ≤ 1`. -/
private lemma lw_pow_mul_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℕ) :
    (1 - t) ^ s * (1 + s * t) ≤ 1 := by
  have hb : 1 + s * t ≤ (1 + t) ^ s := one_add_mul_le_pow (by linarith) s
  calc (1 - t) ^ s * (1 + s * t) ≤ (1 - t) ^ s * (1 + t) ^ s :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)
    _ = (1 - t ^ 2) ^ s := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- The numerical core of the marked mass: `s/(3r̂) ≤ 1 − (1 − 1/r)^s` for `1 ≤ r ≤ 2r̂`,
`s ≤ r̂`. -/
private lemma lw_mass_num {s rh r : ℕ} (hs : 0 < s) (hsr : s ≤ rh) (hr0 : 0 < r)
    (hr : r ≤ 2 * rh) :
    (s : ℝ) / (3 * rh) ≤ ((r : ℝ) ^ s - ((r : ℝ) - 1) ^ s) / (r : ℝ) ^ s := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hRs : (0 : ℝ) < (r : ℝ) ^ s := by positivity
  have hrh : (0 : ℝ) < rh := by exact_mod_cast hs.trans_le hsr
  have hsr' : (s : ℝ) ≤ rh := by exact_mod_cast hsr
  have hr' : (r : ℝ) ≤ 2 * rh := by exact_mod_cast hr
  have hkey : ((r : ℝ) - 1) ^ s * (r + s) ≤ (r : ℝ) ^ s * r := by
    have h := lw_pow_mul_le (1 / (r : ℝ)) (by positivity)
      (by rw [div_le_one (by linarith)]; exact hR) s
    have h1r : (1 - 1 / (r : ℝ)) * r = r - 1 := by field_simp
    have h2r : (1 + s * (1 / (r : ℝ))) * r = r + s := by field_simp
    have he : ((r : ℝ) - 1) ^ s * (r + s) = (1 - 1 / (r : ℝ)) ^ s * (1 + s * (1 / r)) *
        ((r : ℝ) ^ s * r) := by
      rw [← h1r, mul_pow, ← h2r]
      ring
    rw [he]
    nlinarith [mul_pos hRs (by linarith : (0 : ℝ) < r)]
  have hX : ((r : ℝ) - 1) ^ s ≤ (r : ℝ) ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
  rw [div_le_div_iff₀ (by positivity) hRs]
  have h1 : (s : ℝ) * (r : ℝ) ^ s ≤ ((r : ℝ) ^ s - ((r : ℝ) - 1) ^ s) * (r + s) := by
    nlinarith
  have h2 : ((r : ℝ) ^ s - ((r : ℝ) - 1) ^ s) * (r + s) ≤
      ((r : ℝ) ^ s - ((r : ℝ) - 1) ^ s) * (3 * rh) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private theorem lw_listπ_marked_ge (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {s rh : ℕ} (hs : 0 < s)
    (hsr : s ≤ rh) (x : V → Bool) (hx : HasCollision G x)
    (hr : (markedIn B x).card ≤ 2 * rh) :
    (s : ℝ) / (3 * rh) ≤ ∑ u : ListConf V s, if listMarked G A B x u then listπ B x u else 0 := by
  obtain ⟨a, b, ha, hb, hadj, hxa, hxb⟩ :
      ∃ a b, a ∈ A ∧ b ∈ B ∧ G.Adj b a ∧ x a = true ∧ x b = true := by
    obtain ⟨u, v, huv, hxu, hxv⟩ := hx
    rcases hAB u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, hu, hv, huv.symm, hxu, hxv⟩
    · exact ⟨v, u, hv, hu, huv, hxv, hxu⟩
  set M := markedIn B x with hM
  have hbM : b ∈ M := Finset.mem_filter.mpr ⟨hb, hxb⟩
  set r := M.card with hr_def
  have hr0 : 0 < r := Finset.card_pos.mpr ⟨b, hbM⟩
  set D : Finset (Fin s → V) :=
    Fintype.piFinset (fun _ => M) \ Fintype.piFinset (fun _ => M.erase b) with hD
  have hsub : Fintype.piFinset (fun _ : Fin s => M.erase b) ⊆ Fintype.piFinset (fun _ => M) :=
    Fintype.piFinset_subset _ _ fun _ => Finset.erase_subset _ _
  have hDcard : D.card = r ^ s - (r - 1) ^ s := by
    rw [hD, Finset.card_sdiff_of_subset hsub, Fintype.card_piFinset, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem hbM, hr_def]
  let φ : (Fin s → V) × Fin s → ListConf V s := fun p => (fun i => some (p.1 i), p.2, none)
  have hφ : Function.Injective φ := by
    rintro ⟨f, j⟩ ⟨g, k⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    refine Prod.ext (funext fun i => ?_) h2
    exact Option.some_injective _ (congrFun h1 i)
  set F := fun u : ListConf V s => if listMarked G A B x u then listπ B x u else 0 with hF
  have hF0 : ∀ u, 0 ≤ F u := by
    intro u
    simp only [hF, listπ]
    split_ifs <;> positivity
  have hFφ : ∀ p ∈ D ×ˢ (univ : Finset (Fin s)), F (φ p) = 1 / ((s : ℝ) * r ^ s) := by
    rintro ⟨f, j⟩ hp
    obtain ⟨hfD, -⟩ := Finset.mem_product.mp hp
    obtain ⟨hfM, hfb⟩ := Finset.mem_sdiff.mp hfD
    rw [Fintype.mem_piFinset] at hfM
    have hgood : ListGood B x (φ (f, j)) := ⟨rfl, fun i => ⟨f i, hfM i, rfl⟩⟩
    have hi : ∃ i, f i = b := by
      by_contra hne
      push Not at hne
      exact hfb (Fintype.mem_piFinset.mpr fun i => Finset.mem_erase.mpr ⟨hne i, hfM i⟩)
    obtain ⟨i, hi⟩ := hi
    have hmk : listMarked G A B x (φ (f, j)) :=
      (lw_listMarked_iff_of_good G A B x _ hgood).mpr
        ⟨a, ha, hxa, i, b, by simp [φ, hi], hadj⟩
    simp only [hF, hmk, listπ, hgood, ite_true]
    rfl
  calc (s : ℝ) / (3 * rh) ≤ ((r : ℝ) ^ s - ((r : ℝ) - 1) ^ s) / (r : ℝ) ^ s :=
        lw_mass_num hs hsr hr0 hr
    _ = ((D ×ˢ (univ : Finset (Fin s))).card : ℝ) * (1 / ((s : ℝ) * r ^ s)) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hDcard,
          Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le r 1) s)]
        push_cast [Nat.cast_sub hr0]
        field_simp
    _ = ∑ p ∈ D ×ˢ (univ : Finset (Fin s)), F (φ p) := by
        rw [Finset.sum_congr rfl hFφ, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ u ∈ (D ×ˢ (univ : Finset (Fin s))).image φ, F u :=
        (Finset.sum_image fun p _ q _ h => hφ h).symm
    _ ≤ ∑ u, F u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hF0 u

/-- **Every marked configuration certifies a collision**, on every configuration and input. -/
theorem hasCollision_of_listMarked (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (x : V → Bool) {s : ℕ} (u : ListConf V s) (h : listMarked G A B x u) : HasCollision G x := by
  exact lw_hasCollision_of_listMarked G A B x u h

/-- **On good configurations the check is the paper's**: some entry has a marked neighbour in
`A`. -/
theorem listMarked_iff_of_good (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (x : V → Bool) {s : ℕ} (u : ListConf V s) (hu : ListGood B x u) :
    listMarked G A B x u ↔ ∃ a ∈ A, x a = true ∧ ∃ i b, u.1 i = some b ∧ G.Adj b a := by
  exact lw_listMarked_iff_of_good G A B x u hu

/-- **The marked mass** [CGKLPZ26, proof of Lemma 2.8]: if `x` has a collision, `s ≤ r̂` and
`r ≤ 2r̂`, the marked configurations have stationary mass at least
`1 − (1 − 1/r)^s ≥ s/(r + s) ≥ s/(3r̂)`. -/
theorem listπ_marked_ge (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {s rh : ℕ} (hs : 0 < s)
    (hsr : s ≤ rh) (x : V → Bool) (hx : HasCollision G x)
    (hr : (markedIn B x).card ≤ 2 * rh) :
    (s : ℝ) / (3 * rh) ≤ ∑ u : ListConf V s, if listMarked G A B x u then listπ B x u else 0 := by
  exact lw_listπ_marked_ge G A B hAB hs hsr x hx hr

/-! ## Combinatorics of the refresh -/

/-- An optional label is a marked label of `B`. -/
@[reducible] private def ch_inM (B : Finset V) (x : V → Bool) (o : Option V) : Prop :=
  ∃ w ∈ markedIn B x, o = some w

/-- A refreshed list, in coordinates: `y'` is `y` with a marked label at `c` iff `y'` agrees with
`y` off `c` and has a marked label at `c`. -/
private lemma ch_upd_iff (B : Finset V) (x : V → Bool) {s : ℕ} (y y' : Fin s → Option V)
    (c : Fin s) :
    (∃ w ∈ markedIn B x, y' = Function.update y c (some w)) ↔
      (∀ i, i ≠ c → y i = y' i) ∧ ch_inM B x (y' c) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun i hi => by simp [hi], w, hw, by simp⟩
  · rintro ⟨h1, w, hw, hc⟩
    refine ⟨w, hw, funext fun i => ?_⟩
    by_cases hi : i = c
    · subst hi; simp [hc]
    · simp [hi, h1 i hi]

/-- Summing over the lists that agree with `y0` off `c` and carry a marked label at `c`. -/
private lemma ch_sum_upd {β : Type*} [AddCommMonoid β] (B : Finset V) (x : V → Bool) {s : ℕ}
    (y0 : Fin s → Option V) (c : Fin s) (F : (Fin s → Option V) → β) :
    ∑ y : Fin s → Option V, (if (∀ i, i ≠ c → y0 i = y i) ∧ ch_inM B x (y c) then F y else 0) =
      ∑ w ∈ markedIn B x, F (Function.update y0 c (some w)) := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_image (f := F) (g := fun w => Function.update y0 c (some w))]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← ch_upd_iff]
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
  · intro w _ w' _ h
    have := congrFun h c
    simpa using this

/-- The number of lists with every entry a marked label of `B` is `r^s`. -/
private lemma ch_card_good (B : Finset V) (x : V → Bool) (s : ℕ) :
    (Finset.univ.filter (fun y : Fin s → Option V => ∀ i, ch_inM B x (y i))).card =
      (markedIn B x).card ^ s := by
  have : Finset.univ.filter (fun y : Fin s → Option V => ∀ i, ch_inM B x (y i)) =
      Fintype.piFinset (fun _ => (markedIn B x).map Function.Embedding.some) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_map, Function.Embedding.some_apply]
    exact forall_congr' fun i => ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩,
      fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
  rw [this, Fintype.card_piFinset, Finset.card_map, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ## The discriminant in closed form -/

/-- Adjacency in the discriminant: both scratches blank, the lists agree off `c = j + j'`, and
both entries at `c` are marked labels of `B`. -/
@[reducible] private def ch_adj (B : Finset V) (x : V → Bool) {s : ℕ} (u v : ListConf V s) :
    Prop :=
  u.2.2 = none ∧ v.2.2 = none ∧ (∀ i, i ≠ u.2.1 + v.2.1 → u.1 i = v.1 i) ∧
    ch_inM B x (u.1 (u.2.1 + v.2.1)) ∧ ch_inM B x (v.1 (u.2.1 + v.2.1))

/-- The discriminant of the refresh chain in closed form (real). -/
private noncomputable def ch_Dm (B : Finset V) (x : V → Bool) {s : ℕ} (u v : ListConf V s) :
    ℝ :=
  if ch_adj B x u v then 1 / ((s : ℝ) * (markedIn B x).card) else 0

/-- **The discriminant** `√(P(u,v) P(v,u))` of the refresh chain in closed form. -/
private lemma ch_sqrt_PP (B : Finset V) (x : V → Bool) {s : ℕ} (u v : ListConf V s) :
    Real.sqrt (listP B x u v * listP B x v u) = ch_Dm B x u v := by
  have hiff : ((v.2.2 = none ∧
      ∃ w ∈ markedIn B x, v.1 = Function.update u.1 (u.2.1 + v.2.1) (some w)) ∧
      (u.2.2 = none ∧
      ∃ w ∈ markedIn B x, u.1 = Function.update v.1 (v.2.1 + u.2.1) (some w))) ↔
      ch_adj B x u v := by
    rw [ch_upd_iff, ch_upd_iff, add_comm v.2.1 u.2.1]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, -, h6⟩
      exact ⟨h4, h1, h2, h6, h3⟩
    · rintro ⟨h4, h1, h2, h6, h3⟩
      exact ⟨⟨h1, h2, h3⟩, h4, fun i hi => (h2 i hi).symm, h6⟩
  have ha : (0 : ℝ) ≤ 1 / ((s : ℝ) * (markedIn B x).card) := by positivity
  unfold listP ch_Dm
  by_cases h3 : ch_adj B x u v
  · have h12 := hiff.mpr h3
    rw [ite_eq_left h12.1, ite_eq_left h12.2, ite_eq_left h3]
    exact Real.sqrt_mul_self ha
  · rw [ite_eq_right h3]
    by_cases h1 : v.2.2 = none ∧
        ∃ w ∈ markedIn B x, v.1 = Function.update u.1 (u.2.1 + v.2.1) (some w)
    · have h2 : ¬ (u.2.2 = none ∧
          ∃ w ∈ markedIn B x, u.1 = Function.update v.1 (v.2.1 + u.2.1) (some w)) :=
        fun h2 => h3 (hiff.mp ⟨h1, h2⟩)
      simp [h2]
    · simp [h1]

/-! ## Coordinate averages -/

/-- **The average over coordinate `c`**: on a list whose entry at `c` is a marked label of `B`,
average over the marked labels written at `c`; zero on the other lists. -/
private noncomputable def ch_E (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s) :
    Module.End ℂ (ListConf V s → ℂ) where
  toFun φ u := if ch_inM B x (u.1 c) then
      (1 / ((markedIn B x).card : ℂ)) *
        ∑ w ∈ markedIn B x, φ (Function.update u.1 c (some w), u.2)
    else 0
  map_add' φ ψ := by
    funext u
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' a φ := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp

/-- The defining formula of `ch_E`. -/
private lemma ch_E_apply (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (φ : ListConf V s → ℂ) (u : ListConf V s) :
    ch_E B x c φ u = if ch_inM B x (u.1 c) then
      (1 / ((markedIn B x).card : ℂ)) *
        ∑ w ∈ markedIn B x, φ (Function.update u.1 c (some w), u.2)
    else 0 := rfl

/-- `ch_E c` at a list refreshed at `c`. -/
private lemma ch_E_upd (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (φ : ListConf V s → ℂ) (y : Fin s → Option V) (q : Fin s × Option V) {w : V}
    (hw : w ∈ markedIn B x) :
    ch_E B x c φ (Function.update y c (some w), q) =
      (1 / ((markedIn B x).card : ℂ)) *
        ∑ w' ∈ markedIn B x, φ (Function.update y c (some w'), q) := by
  rw [ch_E_apply, ite_eq_left ⟨w, hw, by simp⟩]
  simp only [Function.update_idem]

/-- `ch_E c` is idempotent. -/
private lemma ch_E_idem (B : Finset V) (x : V → Bool) {s : ℕ}
    (hr : 0 < (markedIn B x).card) (c : Fin s) :
    ch_E B x c * ch_E B x c = ch_E B x c := by
  apply LinearMap.ext
  intro φ
  funext u
  rw [Module.End.mul_apply, ch_E_apply, ch_E_apply]
  split_ifs with h
  · rw [Finset.sum_congr rfl fun w hw => ch_E_upd B x c φ u.1 u.2 hw, Finset.sum_const,
      nsmul_eq_mul]
    have : ((markedIn B x).card : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  · rfl

/-- Two coordinate averages commute. -/
private lemma ch_E_comm (B : Finset V) (x : V → Bool) {s : ℕ} (c d : Fin s) :
    ch_E B x c * ch_E B x d = ch_E B x d * ch_E B x c := by
  by_cases hcd : c = d
  · rw [hcd]
  apply LinearMap.ext
  intro φ
  funext u
  simp only [Module.End.mul_apply, ch_E_apply, Function.update_of_ne hcd,
    Function.update_of_ne (Ne.symm hcd)]
  by_cases hc : ch_inM B x (u.1 c) <;> by_cases hd : ch_inM B x (u.1 d)
  · simp only [hc, hd, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [Function.update_comm hcd]
  all_goals simp [hc, hd]

/-- The kernel of `ch_E c`: same position and scratch, lists agreeing off `c`, both entries at
`c` marked labels of `B`. -/
private noncomputable def ch_K (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (u v : ListConf V s) : ℂ :=
  if u.2 = v.2 ∧ (∀ i, i ≠ c → u.1 i = v.1 i) ∧ ch_inM B x (u.1 c) ∧ ch_inM B x (v.1 c) then
    1 / ((markedIn B x).card : ℂ) else 0

/-- `ch_E c` is the matrix `ch_K c`. -/
private lemma ch_E_kernel (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (φ : ListConf V s → ℂ) (u : ListConf V s) :
    ch_E B x c φ u = ∑ v, ch_K B x c u v * φ v := by
  rw [ch_E_apply, Fintype.sum_prod_type]
  simp only [ch_K, ite_and, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_ite_eq _ _ _]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : ch_inM B x (u.1 c)
  · simp only [hc, ite_true]
    rw [Finset.mul_sum,
      ← ch_sum_upd B x u.1 c (fun y => 1 / ((markedIn B x).card : ℂ) * φ (y, u.2))]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : ∀ i, i ≠ c → u.1 i = y i <;> by_cases h2 : ch_inM B x (y c) <;> simp [h1, h2]
  · simp [hc]

/-- The kernel of `ch_E c` is symmetric. -/
private lemma ch_K_symm (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (u v : ListConf V s) : ch_K B x c u v = ch_K B x c v u := by
  unfold ch_K
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.symm, fun i hi => (h2 i hi).symm, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.symm, fun i hi => (h2 i hi).symm, h4, h3⟩

/-- The kernel of `ch_E c` is real. -/
private lemma ch_K_star (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (u v : ListConf V s) : star (ch_K B x c u v) = ch_K B x c u v := by
  unfold ch_K
  split_ifs <;> simp

/-- `ch_E c` is self-adjoint. -/
private lemma ch_E_adj (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s)
    (ψ φ : ListConf V s → ℂ) : qInner ψ (ch_E B x c φ) = qInner (ch_E B x c ψ) φ := by
  simp only [qInner_def, ch_E_kernel, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [ch_K_star, ch_K_symm]
  ring

/-- The indicator of the good configurations. -/
private noncomputable def ch_g (B : Finset V) (x : V → Bool) (s : ℕ) : ListConf V s → ℂ :=
  fun u => if ListGood B x u then 1 else 0

/-- Refreshing a coordinate with a marked label keeps a configuration good, if the entry there
was a marked label. -/
private lemma ch_good_upd (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) (c : Fin s)
    (hc : ch_inM B x (u.1 c)) {w : V} (hw : w ∈ markedIn B x) :
    ListGood B x (Function.update u.1 c (some w), u.2) ↔ ListGood B x u := by
  unfold ListGood
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  by_cases hi : i = c
  · subst hi
    simp only [Function.update_self, Option.some.injEq]
    exact ⟨fun _ => hc, fun _ => ⟨w, hw, rfl⟩⟩
  · simp [hi]

/-- The good indicator is fixed by every coordinate average. -/
private lemma ch_E_g (B : Finset V) (x : V → Bool) {s : ℕ} (hr : 0 < (markedIn B x).card)
    (c : Fin s) : ch_E B x c (ch_g B x s) = ch_g B x s := by
  funext u
  rw [ch_E_apply]
  by_cases hc : ch_inM B x (u.1 c)
  · rw [ite_eq_left hc]
    have : ∀ w ∈ markedIn B x,
        ch_g B x s (Function.update u.1 c (some w), u.2) = ch_g B x s u := by
      intro w hw
      unfold ch_g
      rw [if_congr (ch_good_upd B x u c hc hw) rfl rfl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : ((markedIn B x).card : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  · rw [ite_eq_right hc]
    unfold ch_g
    rw [ite_eq_right fun h => hc (h.2 c)]

/-! ## The joint decomposition of the coordinate averages -/

open scoped IsMulCommutative in
/-- **Joint decomposition of commuting idempotents**: `1 = Σ_T p_T` with `e_c p_T = p_T` for
`c ∈ T` and `e_c p_T = 0` for `c ∉ T` (`p_T = Π_{c∈T} e_c Π_{c∉T} (1 − e_c)`). -/
private lemma ch_decomp {A : Type*} [Ring A] {n : ℕ} (e : Fin n → A)
    (hcomm : ∀ a b, e a * e b = e b * e a) (hidem : ∀ a, e a * e a = e a) :
    ∃ p : Finset (Fin n) → A, ∑ T, p T = 1 ∧
      ∀ c T, e c * p T = if c ∈ T then p T else 0 := by
  have hc : (Set.range e).Pairwise Commute := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact hcomm a b
  have := Subring.isMulCommutative_closure hc
  let e' : Fin n → Subring.closure (Set.range e) :=
    fun c => ⟨e c, Subring.subset_closure ⟨c, rfl⟩⟩
  let p' : Finset (Fin n) → Subring.closure (Set.range e) :=
    fun T => (∏ c ∈ T, e' c) * ∏ c ∈ Tᶜ, (1 - e' c)
  have hidem' : ∀ c, e' c * e' c = e' c := fun c => Subtype.ext (hidem c)
  refine ⟨fun T => (p' T : A), ?_, fun c T => ?_⟩
  · have h1 : ∑ T, p' T = 1 := by
      rw [← Fintype.prod_add]
      simp
    have := congrArg (fun z : Subring.closure (Set.range e) => (z : A)) h1
    simpa using this
  · have key : e' c * p' T = if c ∈ T then p' T else 0 := by
      by_cases hcT : c ∈ T
      · rw [ite_eq_left hcT]
        simp only [p']
        rw [← Finset.mul_prod_erase T e' hcT, ← mul_assoc, ← mul_assoc, hidem']
      · rw [ite_eq_right hcT]
        have hcT' : c ∈ Tᶜ := Finset.mem_compl.mpr hcT
        simp only [p']
        rw [← Finset.mul_prod_erase Tᶜ _ hcT']
        have h0 : e' c * (1 - e' c) = 0 := by rw [mul_sub, mul_one, hidem', sub_self]
        calc e' c * ((∏ c ∈ T, e' c) * ((1 - e' c) * ∏ x ∈ Tᶜ.erase c, (1 - e' x)))
            = (e' c * (1 - e' c)) * ((∏ c ∈ T, e' c) * ∏ x ∈ Tᶜ.erase c, (1 - e' x)) := by
              ring
          _ = 0 := by rw [h0, zero_mul]
    have := congrArg (fun z : Subring.closure (Set.range e) => (z : A)) key
    by_cases hcT : c ∈ T
    · simpa [hcT] using this
    · simpa [hcT] using this

/-! ## Typed vectors -/

/-- `ψ` has type `T`: the average over `c` fixes `ψ` for `c ∈ T` and kills it for `c ∉ T`. -/
private def ch_Typ (B : Finset V) (x : V → Bool) {s : ℕ} (T : Finset (Fin s))
    (ψ : ListConf V s → ℂ) : Prop :=
  ∀ c, ch_E B x c ψ = if c ∈ T then ψ else 0

/-- Vectors of different types are orthogonal. -/
private lemma ch_typ_orth (B : Finset V) (x : V → Bool) {s : ℕ} {T T' : Finset (Fin s)}
    (hTT : T ≠ T') {ψ χ : ListConf V s → ℂ} (hψ : ch_Typ B x T ψ) (hχ : ch_Typ B x T' χ) :
    qInner ψ χ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ¬ (c ∈ T ↔ c ∈ T') := by
    by_contra h
    push Not at h
    exact hTT (Finset.ext h)
  have e1 := hψ c
  have e2 := hχ c
  by_cases h1 : c ∈ T
  · have h2 : c ∉ T' := fun h2 => hc ⟨fun _ => h2, fun _ => h1⟩
    rw [ite_eq_left h1] at e1
    rw [ite_eq_right h2] at e2
    rw [← e1, ← ch_E_adj, e2, qInner_zero_right]
  · have h2 : c ∈ T' := by
      by_contra h2
      exact hc ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    rw [ite_eq_right h1] at e1
    rw [ite_eq_left h2] at e2
    rw [← e2, ch_E_adj, e1, qInner_zero_left]

/-- **Pythagoras** for a pairwise orthogonal finite family. -/
private lemma ch_pyth {ι H : Type*} [DecidableEq ι] [Fintype H] [DecidableEq H] (F : Finset ι)
    (ψ : ι → H → ℂ) (h : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → qInner (ψ a) (ψ b) = 0) :
    qNormSq (∑ i ∈ F, ψ i) = ∑ i ∈ F, qNormSq (ψ i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qNormSq_add, qInner_sum_right,
      ih fun a' ha' b hb hab => h a' (Finset.mem_insert_of_mem ha') b
        (Finset.mem_insert_of_mem hb) hab]
    have : ∑ b ∈ F, qInner (ψ a) (ψ b) = 0 := Finset.sum_eq_zero fun b hb =>
      h a (Finset.mem_insert_self a F) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    rw [this]
    simp

/-! ## The discriminant as an operator -/

/-- The discriminant as an operator: `(y, j, z) ↦ [z = none] (1/s) Σ_k (E_{j+k} φ)(y, k, none)`. -/
private noncomputable def ch_Dop (B : Finset V) (x : V → Bool) {s : ℕ}
    (φ : ListConf V s → ℂ) : ListConf V s → ℂ := fun u =>
  if u.2.2 = none then (1 / (s : ℂ)) * ∑ k : Fin s, ch_E B x (u.2.1 + k) φ (u.1, k, none)
  else 0

/-- **The discriminant is `(1/s) Σ_c F_c ⊗ E_c` on blank scratch**, zero on dirty scratch. -/
private lemma ch_disc_mulVec (B : Finset V) (x : V → Bool) {s : ℕ} (φ : ListConf V s → ℂ)
    (u : ListConf V s) :
    ∑ v, ((ch_Dm B x u v : ℝ) : ℂ) * φ v = ch_Dop B x φ u := by
  unfold ch_Dop
  by_cases hu : u.2.2 = none
  · rw [ite_eq_left hu]
    simp only [ch_E_kernel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hclaim : ∑ k : Fin s, (1 / (s : ℂ)) * ch_K B x (u.2.1 + k) (u.1, k, none) v =
        ((ch_Dm B x u v : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single v.2.1]
      · unfold ch_K ch_Dm ch_adj
        have hv : ((v.2.1, none) = v.2) ↔ v.2.2 = none := by
          rw [Prod.ext_iff]; simp [eq_comm]
        by_cases h : v.2.2 = none ∧ (∀ i, i ≠ u.2.1 + v.2.1 → u.1 i = v.1 i) ∧
            ch_inM B x (u.1 (u.2.1 + v.2.1)) ∧ ch_inM B x (v.1 (u.2.1 + v.2.1))
        · rw [ite_eq_left ⟨hv.mpr h.1, h.2⟩, ite_eq_left ⟨hu, h⟩]
          push_cast
          ring
        · rw [ite_eq_right fun h' => h ⟨hv.mp h'.1, h'.2⟩, ite_eq_right fun h' => h h'.2]
          simp
      · intro k _ hk
        unfold ch_K
        rw [ite_eq_right fun h' => hk (congrArg Prod.fst h'.1)]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← hclaim, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun v _ => ?_
    unfold ch_Dm
    rw [ite_eq_right fun h => hu h.1]
    simp

/-! ## The discriminant on typed vectors -/

/-- The discriminant on vectors of type `T`:
`(y, j, z) ↦ [z = none] (1/s) Σ_{k : j + k ∈ T} φ (y, k, none)`. -/
private noncomputable def ch_L {s : ℕ} (T : Finset (Fin s)) (φ : ListConf V s → ℂ) :
    ListConf V s → ℂ := fun u =>
  if u.2.2 = none then
    (1 / (s : ℂ)) * ∑ k : Fin s, (if u.2.1 + k ∈ T then φ (u.1, k, none) else 0)
  else 0

/-- On a vector of type `T` the discriminant is `ch_L T`. -/
private lemma ch_Dop_typ (B : Finset V) (x : V → Bool) {s : ℕ} {T : Finset (Fin s)}
    {φ : ListConf V s → ℂ} (hφ : ch_Typ B x T φ) : ch_Dop B x φ = ch_L T φ := by
  unfold ch_Typ at hφ
  funext u
  unfold ch_Dop ch_L
  simp only [hφ, ite_apply, Pi.zero_apply]

/-- The coordinate averages commute with `ch_L T`. -/
private lemma ch_E_L (B : Finset V) (x : V → Bool) {s : ℕ} (c : Fin s) (T : Finset (Fin s))
    (φ : ListConf V s → ℂ) : ch_E B x c (ch_L T φ) = ch_L T (ch_E B x c φ) := by
  funext u
  simp only [ch_E_apply, ch_L]
  by_cases hc : ch_inM B x (u.1 c) <;> by_cases hz : u.2.2 = none
  · rw [ite_eq_left hc, ite_eq_left hz]
    simp only [hz, ite_true, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    · simp
  · rw [ite_eq_left hc, ite_eq_right hz]
    simp [hz]
  · rw [ite_eq_right hc, ite_eq_left hz]
    simp [hc]
  · rw [ite_eq_right hc, ite_eq_right hz]

/-- `ch_L T` preserves the type `T`. -/
private lemma ch_L_typ (B : Finset V) (x : V → Bool) {s : ℕ} {T : Finset (Fin s)}
    {φ : ListConf V s → ℂ} (hφ : ch_Typ B x T φ) : ch_Typ B x T (ch_L T φ) := by
  intro c
  rw [ch_E_L, hφ c]
  by_cases hc : c ∈ T
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    funext u
    simp [ch_L]

/-- Shifting the summation variable of `Fin s`. -/
private lemma ch_sum_shift {s : ℕ} [NeZero s] {M : Type*} [AddCommMonoid M] (j : Fin s)
    (f : Fin s → M) : ∑ k, f (j + k) = ∑ k, f k :=
  Fintype.sum_bijective (j + ·) (Equiv.addLeft j).bijective _ _ (fun _ => rfl)

/-- `#{k : j + k ∈ T} = #T`. -/
private lemma ch_count {s : ℕ} [NeZero s] (T : Finset (Fin s)) (j : Fin s) :
    ∑ k, (if j + k ∈ T then (1 : ℝ) else 0) = T.card := by
  rw [ch_sum_shift j (fun k => if k ∈ T then (1 : ℝ) else 0)]
  simp

/-- Cauchy–Schwarz for a finite sum of complex numbers. -/
private lemma ch_normSq_sum_le {ι : Type*} (F : Finset ι) (b : ι → ℂ) :
    Complex.normSq (∑ k ∈ F, b k) ≤ (F.card : ℝ) * ∑ k ∈ F, Complex.normSq (b k) := by
  rw [Complex.normSq_eq_norm_sq]
  calc ‖∑ k ∈ F, b k‖ ^ 2 ≤ (∑ k ∈ F, ‖b k‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ F.card * ∑ k ∈ F, ‖b k‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun k => ‖b k‖)
        simpa using h
    _ = _ := by simp [Complex.normSq_eq_norm_sq]

/-- **The Schur bound** for `ch_L T`: norm at most `#T / s`. -/
private lemma ch_L_norm {s : ℕ} [NeZero s] (T : Finset (Fin s)) (φ : ListConf V s → ℂ) :
    qNormSq (ch_L T φ) ≤ ((T.card : ℝ) / s) ^ 2 * qNormSq φ := by
  have hpt : ∀ (y : Fin s → Option V) (j : Fin s),
      Complex.normSq (ch_L T φ (y, j, none)) ≤ (1 / (s : ℝ)) ^ 2 *
        ((T.card : ℝ) * ∑ k, if j + k ∈ T then Complex.normSq (φ (y, k, none)) else 0) := by
    intro y j
    simp only [ch_L, ite_true]
    rw [Complex.normSq_mul]
    have h1 : Complex.normSq (1 / (s : ℂ)) = (1 / (s : ℝ)) ^ 2 := by
      rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_natCast]
      ring
    rw [h1]
    gcongr
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hc : ((Finset.univ.filter (fun k => j + k ∈ T)).card : ℝ) = T.card := by
      rw [← ch_count T j, Finset.card_filter]
      push_cast
      rfl
    rw [← hc]
    exact ch_normSq_sum_le _ _
  rw [qNormSq_def, qNormSq_def]
  have hL : ∑ u, Complex.normSq (ch_L T φ u) =
      ∑ y, ∑ j, Complex.normSq (ch_L T φ (y, j, none)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_option]
    simp [ch_L]
  have hR : ∑ y, ∑ k, Complex.normSq (φ (y, k, none)) ≤ ∑ u, Complex.normSq (φ u) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.single_le_sum (f := fun z => Complex.normSq (φ (y, k, z)))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ none)
  have hmid : ∀ y, ∑ j, (1 / (s : ℝ)) ^ 2 * ((T.card : ℝ) *
      ∑ k, if j + k ∈ T then Complex.normSq (φ (y, k, none)) else 0) =
      ((T.card : ℝ) / s) ^ 2 * ∑ k, Complex.normSq (φ (y, k, none)) := by
    intro y
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have : ∀ k, ∑ j, (if j + k ∈ T then Complex.normSq (φ (y, k, none)) else 0) =
        T.card * Complex.normSq (φ (y, k, none)) := by
      intro k
      rw [← ch_count T k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm j k]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum]
    ring
  rw [hL]
  calc ∑ y, ∑ j, Complex.normSq (ch_L T φ (y, j, none))
      ≤ ∑ y, ∑ j, (1 / (s : ℝ)) ^ 2 * ((T.card : ℝ) *
          ∑ k, if j + k ∈ T then Complex.normSq (φ (y, k, none)) else 0) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => hpt y j
    _ = ((T.card : ℝ) / s) ^ 2 * ∑ y, ∑ k, Complex.normSq (φ (y, k, none)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => hmid y
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

/-! ## The stationary component -/

/-- The good indicator in coordinates. -/
private lemma ch_g_apply (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) :
    ch_g B x s u = if u.2.2 = none ∧ ∀ i, ch_inM B x (u.1 i) then 1 else 0 :=
  if_congr Iff.rfl rfl rfl

/-- A vector fixed by the average over `c` is unchanged by refreshing a marked entry at `c`. -/
private lemma ch_inv_upd (B : Finset V) (x : V → Bool) {s : ℕ} {c : Fin s}
    {ψ : ListConf V s → ℂ} (hψ : ch_E B x c ψ = ψ) (y : Fin s → Option V)
    (q : Fin s × Option V) (hy : ch_inM B x (y c)) {w : V} (hw : w ∈ markedIn B x) :
    ψ (Function.update y c (some w), q) = ψ (y, q) := by
  have h1 : ψ (Function.update y c (some w), q) = (1 / ((markedIn B x).card : ℂ)) *
      ∑ w' ∈ markedIn B x, ψ (Function.update y c (some w'), q) := by
    conv_lhs => rw [← hψ]
    exact ch_E_upd B x c ψ y q hw
  have h2 : ψ (y, q) = (1 / ((markedIn B x).card : ℂ)) *
      ∑ w' ∈ markedIn B x, ψ (Function.update y c (some w'), q) := by
    conv_lhs => rw [← hψ]
    rw [ch_E_apply, ite_eq_left hy]
  rw [h1, h2]

/-- A vector fixed by every coordinate average takes one value on the lists of marked labels. -/
private lemma ch_inv_const (B : Finset V) (x : V → Bool) {s : ℕ} {ψ : ListConf V s → ℂ}
    (hψ : ∀ c, ch_E B x c ψ = ψ) (y y' : Fin s → Option V) (hy : ∀ i, ch_inM B x (y i))
    (hy' : ∀ i, ch_inM B x (y' i)) (q : Fin s × Option V) : ψ (y, q) = ψ (y', q) := by
  have key : ∀ U : Finset (Fin s), ψ (y, q) = ψ (fun i => if i ∈ U then y' i else y i, q) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert c U hc ih =>
      rw [ih]
      obtain ⟨w, hw, hyc⟩ := hy' c
      have hfun : (fun i => if i ∈ insert c U then y' i else y i) =
          Function.update (fun i => if i ∈ U then y' i else y i) c (some w) := by
        funext i
        by_cases hi : i = c
        · subst hi
          simp [hyc]
        · simp [hi, Finset.mem_insert]
      rw [hfun, ch_inv_upd B x (hψ c) _ q _ hw]
      simp only [hc]
      exact hy c
  simpa using key Finset.univ

/-- **The stationary component vanishes**: a vector fixed by every coordinate average and
orthogonal to the good indicator sums to zero over the positions, on every list. -/
private lemma ch_inv_sum (B : Finset V) (x : V → Bool) {s : ℕ} {ψ : ListConf V s → ℂ}
    (hψ : ∀ c, ch_E B x c ψ = ψ) (hg : qInner (ch_g B x s) ψ = 0) (y : Fin s → Option V) :
    ∑ k, ψ (y, k, none) = 0 := by
  by_cases hy : ∀ i, ch_inM B x (y i)
  · have h1 : ∀ y' : Fin s → Option V,
        ∑ q : Fin s × Option V, star (ch_g B x s (y', q)) * ψ (y', q) =
          if ∀ i, ch_inM B x (y' i) then ∑ k, ψ (y, k, none) else 0 := by
      intro y'
      rw [Fintype.sum_prod_type]
      by_cases hy' : ∀ i, ch_inM B x (y' i)
      · rw [ite_eq_left hy']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_option, ch_inv_const B x hψ y' y hy' hy]
        simp [ch_g_apply, hy']
      · rw [ite_eq_right hy']
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => ?_
        rw [ch_g_apply, ite_eq_right fun h => hy' h.2]
        simp
    rw [qInner_def, Fintype.sum_prod_type, Finset.sum_congr rfl fun y' _ => h1 y',
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hg
    have hN : ((Finset.univ.filter (fun y' : Fin s → Option V =>
        ∀ i, ch_inM B x (y' i))).card : ℂ) ≠ 0 := by
      have : 0 < (Finset.univ.filter (fun y' : Fin s → Option V =>
          ∀ i, ch_inM B x (y' i))).card :=
        Finset.card_pos.mpr ⟨y, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hy⟩
      exact_mod_cast this.ne'
    exact (mul_eq_zero.mp hg).resolve_left hN
  · obtain ⟨i, hi⟩ := not_forall.mp hy
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← hψ i, ch_E_apply, ite_eq_right hi]

/-! ## The chain -/

/-- `listπ` in coordinates. -/
private lemma ch_π_apply (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) :
    listπ B x u = if u.2.2 = none ∧ ∀ i, ch_inM B x (u.1 i) then
      1 / ((s : ℝ) * (markedIn B x).card ^ s) else 0 :=
  if_congr Iff.rfl rfl rfl

/-- The rows of the refresh chain sum to one. -/
private lemma ch_P_row (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) (u : ListConf V s) : ∑ v, listP B x u v = 1 := by
  have hrow : ∀ k : Fin s, ∑ y' : Fin s → Option V, listP B x u (y', k, none) = 1 / s := by
    intro k
    have hP : ∀ y' : Fin s → Option V, listP B x u (y', k, none) =
        if (∀ i, i ≠ u.2.1 + k → u.1 i = y' i) ∧ ch_inM B x (y' (u.2.1 + k)) then
          1 / ((s : ℝ) * (markedIn B x).card) else 0 := fun y' =>
      if_congr ⟨fun h => (ch_upd_iff B x u.1 y' _).mp h.2,
        fun h => ⟨rfl, (ch_upd_iff B x u.1 y' _).mpr h⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl fun y' _ => hP y',
      ch_sum_upd B x u.1 (u.2.1 + k) (fun _ => 1 / ((s : ℝ) * (markedIn B x).card)),
      Finset.sum_const, nsmul_eq_mul]
    have : ((markedIn B x).card : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have hsome : ∀ (k : Fin s) (a : V) (y' : Fin s → Option V),
      listP B x u (y', k, some a) = 0 := by
    intro k a y'
    unfold listP
    rw [ite_eq_right fun h => Option.some_ne_none a h.1]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, hrow, hsome, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

/-- The stationary distribution sums to one. -/
private lemma ch_π_sum (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) : ∑ u : ListConf V s, listπ B x u = 1 := by
  have h1 : ∀ y' : Fin s → Option V, ∑ q : Fin s × Option V, listπ B x (y', q) =
      if ∀ i, ch_inM B x (y' i) then
        (s : ℝ) * (1 / ((s : ℝ) * (markedIn B x).card ^ s)) else 0 := by
    intro y'
    rw [Fintype.sum_prod_type]
    by_cases hy' : ∀ i, ch_inM B x (y' i)
    · rw [ite_eq_left hy']
      simp [ch_π_apply, hy']
    · rw [ite_eq_right hy']
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => ?_
      rw [ch_π_apply, ite_eq_right fun h => hy' h.2]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun y' _ => h1 y', Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ch_card_good]
  have : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have : ((markedIn B x).card : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp

/-- The constant of `√π`. -/
private noncomputable def ch_c0 (B : Finset V) (x : V → Bool) (s : ℕ) : ℂ :=
  ((Real.sqrt (1 / ((s : ℝ) * (markedIn B x).card ^ s)) : ℝ) : ℂ)

/-- `√π` is a multiple of the good indicator. -/
private lemma ch_sqrtπ (B : Finset V) (x : V → Bool) (s : ℕ) :
    (fun v : ListConf V s => ((Real.sqrt (listπ B x v) : ℝ) : ℂ)) =
      ch_c0 B x s • ch_g B x s := by
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, listπ, ch_g, ch_c0]
  split_ifs <;> simp

/-- The discriminant fixes the good indicator (up to a constant). -/
private lemma ch_Dop_fix (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) (c : ℂ) :
    ch_Dop B x (c • ch_g B x s) = c • ch_g B x s := by
  funext u
  unfold ch_Dop
  simp only [map_smul, ch_E_g B x hr, Pi.smul_apply, smul_eq_mul, ch_g_apply]
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  by_cases hu : u.2.2 = none
  · by_cases hy : ∀ i, ch_inM B x (u.1 i)
    · simp only [hu, hy, ite_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · simp [hu, hy]
  · simp [hu]

/-- The fixed-point equation `D √π = √π`. -/
private lemma ch_fix (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) (u : ListConf V s) :
    ∑ v, Real.sqrt (listP B x u v * listP B x v u) * Real.sqrt (listπ B x v) =
      Real.sqrt (listπ B x u) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ch_sqrt_PP]
  have h := ch_disc_mulVec B x (fun v => ((Real.sqrt (listπ B x v) : ℝ) : ℂ)) u
  rw [h, ch_sqrtπ, ch_Dop_fix B x hs hr]
  exact (congrFun (ch_sqrtπ B x s) u).symm

/-- The refresh chain is an ideal walk chain once some label of `B` is marked. -/
private theorem ch_lw_chain (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) :
    ∃ Q : WalkChain (ListConf V s), Q.P = listP B x ∧ Q.π = listπ B x :=
  ⟨{ P := listP B x
     π := listπ B x
     P_nonneg := fun u v => by unfold listP; split_ifs <;> positivity
     P_row := ch_P_row B x hs hr
     π_nonneg := fun u => by unfold listπ; split_ifs <;> positivity
     π_sum := ch_π_sum B x hs hr
     fix := ch_fix B x hs hr }, rfl, rfl⟩

/-! ## The gap -/

/-- A walk chain with the refresh chain forces a marked label of `B`. -/
private lemma ch_r_pos (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (Q : WalkChain (ListConf V s)) (hP : Q.P = listP B x) : 0 < (markedIn B x).card := by
  by_contra h
  have h0 : (markedIn B x).card = 0 := by omega
  have := Q.P_row (fun _ => none, ⟨0, hs⟩, none)
  rw [hP] at this
  simp [listP, h0] at this

/-- The discriminant of a walk chain with the refresh chain is `ch_Dop`. -/
private lemma ch_disc_eq (B : Finset V) (x : V → Bool) {s : ℕ} (Q : WalkChain (ListConf V s))
    (hP : Q.P = listP B x) (φ : ListConf V s → ℂ) : Q.disc *ᵥ φ = ch_Dop B x φ := by
  funext u
  rw [← ch_disc_mulVec]
  simp only [Matrix.mulVec, dotProduct, WalkChain.disc, hP, ch_sqrt_PP]

/-- Orthogonality to `√π` is orthogonality to the good indicator. -/
private lemma ch_g_orth (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) (Q : WalkChain (ListConf V s)) (hπ : Q.π = listπ B x)
    (y : ListConf V s → ℂ) (hy : qInner Q.r y = 0) : qInner (ch_g B x s) y = 0 := by
  have hQr : Q.r = ch_c0 B x s • ch_g B x s := by
    rw [← ch_sqrtπ]
    funext v
    simp only [WalkChain.r, hπ]
  rw [hQr, qInner_smul_left] at hy
  have hc0 : star (ch_c0 B x s) ≠ 0 := by
    rw [star_ne_zero]
    unfold ch_c0
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (mul_eq_zero.mp hy).resolve_left hc0

/-- The absolute gap `1/s` of the refresh chain on all configurations. -/
private theorem ch_lw_gap (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (Q : WalkChain (ListConf V s))
    (hP : Q.P = listP B x) (hπ : Q.π = listπ B x) (y : ListConf V s → ℂ)
    (hy : qInner Q.r y = 0) :
    qNormSq (Q.disc *ᵥ y) ≤ (1 - 1 / (s : ℝ)) ^ 2 * qNormSq y := by
  have : NeZero s := ⟨hs.ne'⟩
  have hr := ch_r_pos B x hs Q hP
  have hg := ch_g_orth B x hs hr Q hπ y hy
  obtain ⟨p, hp1, hpE⟩ := ch_decomp (ch_E B x (s := s)) (ch_E_comm B x) (ch_E_idem B x hr)
  have hsum : ∑ T, p T y = y := by
    have := congrArg (fun f : Module.End ℂ (ListConf V s → ℂ) => f y) hp1
    simpa [LinearMap.sum_apply] using this
  have htyp : ∀ T, ch_Typ B x T (p T y) := by
    intro T c
    have := congrArg (fun f : Module.End ℂ (ListConf V s → ℂ) => f y) (hpE c T)
    simp only [Module.End.mul_apply] at this
    rw [this]
    split_ifs <;> rfl
  have hdisc : Q.disc *ᵥ y = ∑ T, ch_L T (p T y) := by
    conv_lhs => rw [← hsum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [ch_disc_eq B x Q hP, ch_Dop_typ B x (htyp T)]
  have horth1 : qNormSq (∑ T, ch_L T (p T y)) = ∑ T, qNormSq (ch_L T (p T y)) :=
    ch_pyth _ _ fun a _ b _ hab =>
      ch_typ_orth B x hab (ch_L_typ B x (htyp a)) (ch_L_typ B x (htyp b))
  have horth2 : qNormSq y = ∑ T, qNormSq (p T y) := by
    conv_lhs => rw [← hsum]
    exact ch_pyth _ _ fun a _ b _ hab => ch_typ_orth B x hab (htyp a) (htyp b)
  have hgT : ∀ T, T ≠ Finset.univ → qInner (ch_g B x s) (p T y) = 0 := by
    intro T hT
    obtain ⟨c, hc⟩ : ∃ c, c ∉ T := by
      by_contra h
      push Not at h
      exact hT (Finset.eq_univ_iff_forall.mpr h)
    have h0 := htyp T c
    rw [ite_eq_right hc] at h0
    rw [← ch_E_g B x hr c, ← ch_E_adj, h0, qInner_zero_right]
  have hguniv : qInner (ch_g B x s) (p Finset.univ y) = 0 := by
    rw [← hg]
    conv_rhs => rw [← hsum]
    rw [qInner_sum_right, Finset.sum_eq_single Finset.univ (fun T _ hT => hgT T hT)
      (fun h => absurd (Finset.mem_univ _) h)]
  have hbound : ∀ T, qNormSq (ch_L T (p T y)) ≤ (1 - 1 / (s : ℝ)) ^ 2 * qNormSq (p T y) := by
    intro T
    by_cases hT : T = Finset.univ
    · subst hT
      have hz : ch_L Finset.univ (p Finset.univ y) = 0 := by
        have hinv : ∀ c, ch_E B x c (p Finset.univ y) = p Finset.univ y := fun c => by
          rw [htyp Finset.univ c, ite_eq_left (Finset.mem_univ c)]
        funext u
        simp only [ch_L, Finset.mem_univ, ite_true, ch_inv_sum B x hinv hguniv u.1, mul_zero,
          ite_self, Pi.zero_apply]
      rw [hz, qNormSq_zero]
      exact mul_nonneg (sq_nonneg _) (qNormSq_nonneg _)
    · calc qNormSq (ch_L T (p T y)) ≤ ((T.card : ℝ) / s) ^ 2 * qNormSq (p T y) :=
            ch_L_norm T (p T y)
        _ ≤ _ := by
          have hlt : T.card < s := by
            have := (Finset.card_lt_iff_ne_univ T).mpr hT
            simpa using this
          have hlt' : (T.card : ℝ) + 1 ≤ s := by exact_mod_cast hlt
          have hs' : (0 : ℝ) < s := by exact_mod_cast hs
          have hle : (T.card : ℝ) / s ≤ 1 - 1 / s := by
            rw [div_le_iff₀ hs', sub_mul, one_mul, div_mul_cancel₀ _ hs'.ne']
            linarith
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2)
            (qNormSq_nonneg _)
  rw [hdisc, horth1, horth2, Finset.mul_sum]
  exact Finset.sum_le_sum fun T _ => hbound T


/-! ## Generic facts -/

section UpGeneric

variable {H : Type} [Fintype H] [DecidableEq H]

/-- A matrix entry read off a basis vector. -/
private lemma up_mulVec_qBasis_apply (M : Matrix H H ℂ) (i j : H) :
    (M *ᵥ qBasis j) i = M i j := by
  simp [Matrix.mulVec, dotProduct, qBasis_apply]

/-- A flag projector on a basis vector. -/
private lemma up_flagProj_qBasis (c : H → Bool) (r : H) :
    flagProj c *ᵥ qBasis r = if c r then qBasis r else 0 := by
  funext h
  rw [flagProj_mulVec, goodPart_apply]
  by_cases hh : h = r
  · subst hh
    by_cases hc : c h <;> simp [hc]
  · by_cases hc : c r <;> simp [hh, hc]

/-- A basis permutation preserving a flag commutes with its projector. -/
private lemma up_qPerm_comm (σ : Equiv.Perm H) (c : H → Bool) (h : ∀ p, c (σ p) = c p) :
    qPerm σ * flagProj c = flagProj c * qPerm σ := by
  refine matrix_ext_of_mulVec_qBasis fun r => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, up_flagProj_qBasis, qPerm_mulVec_qBasis,
    up_flagProj_qBasis, h]
  by_cases hc : c r <;> simp [hc, qPerm_mulVec_qBasis]

/-- `|ψ⟩⟨ψ|` commutes with a self-adjoint `B` fixing `ψ`. -/
private lemma up_commute_ketbra {B : Matrix H H ℂ} (hB : Bᴴ = B) {ψ : H → ℂ}
    (hψ : B *ᵥ ψ = ψ) : Commute (ketbra ψ) B := by
  change ketbra ψ * B = B * ketbra ψ
  rw [ketbra, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, hψ]
  congr 1
  rw [show star ψ ᵥ* B = star ψ ᵥ* Bᴴ by rw [hB], ← Matrix.star_mulVec, hψ]

/-- A basis vector splits along any factorization. -/
private lemma up_qBasis_split {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ]
    [DecidableEq δ] (e : H ≃ γ × δ) (p : H) :
    qBasis p = splitVec e (qBasis (e p).1) (qBasis (e p).2) := by
  funext b
  rw [splitVec_apply, qBasis_apply, qBasis_apply, qBasis_apply]
  by_cases hb : b = p
  · subst hb
    simp
  · have : ¬ ((e b).1 = (e p).1 ∧ (e b).2 = (e p).2) := fun h =>
      hb (e.injective (Prod.ext h.1 h.2))
    by_cases h1 : (e b).1 = (e p).1
    · simp [hb, h1, show ¬ (e b).2 = (e p).2 from fun h2 => this ⟨h1, h2⟩]
    · simp [hb, h1]

end UpGeneric

/-! ## The index transport from `V` to `V × E` -/

section UpTransport

variable {E W : Type} [Fintype E] [DecidableEq E] [Inhabited E] [Fintype W] [DecidableEq W]

/-- The basis states over `V × E` outside the transported part: index `some (v, e)` with
`e ≠ default`. -/
private abbrev up_Cmp (V E W : Type) [Inhabited E] : Type :=
  V × {e : E // e ≠ default} × Option Bool × W

/-- The basis over `V × E`, split into the transported basis over `V` (index `some v` read as
`some (v, default)`) and the rest. -/
private def up_tq (V E W : Type) [Inhabited E] [DecidableEq E] :
    QBasis (V × E) Bool W ≃ QBasis V Bool W ⊕ up_Cmp V E W where
  toFun p := match p with
    | (none, t, w) => Sum.inl (none, t, w)
    | (some (v, e), t, w) =>
        if h : e = default then Sum.inl (some v, t, w) else Sum.inr (v, ⟨e, h⟩, t, w)
  invFun q := match q with
    | Sum.inl (k, t, w) => (k.map (fun v => (v, default)), t, w)
    | Sum.inr (v, e, t, w) => (some (v, e.1), t, w)
  left_inv := by
    rintro ⟨_ | ⟨v, e⟩, t, w⟩
    · rfl
    · by_cases h : e = default
      · subst h
        simp
      · simp [h]
  right_inv := by
    rintro (⟨_ | v, t, w⟩ | ⟨v, ⟨e, he⟩, t, w⟩)
    · rfl
    · simp
    · simp [he]

/-- A block-diagonal operator over `V × E`: `A` on the transported part, `B` on the rest. -/
private def up_blk (A : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ)
    (B : Matrix (up_Cmp V E W) (up_Cmp V E W) ℂ) :
    Matrix (QBasis (V × E) Bool W) (QBasis (V × E) Bool W) ℂ :=
  (Matrix.fromBlocks A 0 0 B).submatrix (up_tq V E W) (up_tq V E W)

/-- Block-diagonal operators multiply blockwise. -/
private lemma up_blk_mul (A A' : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ)
    (B B' : Matrix (up_Cmp V E W) (up_Cmp V E W) ℂ) :
    up_blk A B * up_blk A' B' = up_blk (A * A') (B * B') := by
  rw [up_blk, up_blk, up_blk, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

/-- The identity is block diagonal. -/
private lemma up_blk_one :
    up_blk (E := E) (1 : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ) 1 = 1 := by
  rw [up_blk, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- The adjoint of a block-diagonal operator. -/
private lemma up_blk_conjTranspose (A : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ)
    (B : Matrix (up_Cmp V E W) (up_Cmp V E W) ℂ) : (up_blk A B)ᴴ = up_blk Aᴴ Bᴴ := by
  rw [up_blk, up_blk, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  simp

/-- A block-diagonal operator with unitary blocks is unitary. -/
private lemma up_blk_mem {A : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ}
    {B : Matrix (up_Cmp V E W) (up_Cmp V E W) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (QBasis V Bool W) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (up_Cmp V E W) ℂ) :
    up_blk A B ∈ Matrix.unitaryGroup (QBasis (V × E) Bool W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, up_blk_conjTranspose,
    up_blk_mul, conjTranspose_mul_self_of_unitary hA, conjTranspose_mul_self_of_unitary hB,
    up_blk_one]

/-- A state over `V`, carried to the transported part of the basis over `V × E`. -/
private def up_emb (φ : QBasis V Bool W → ℂ) : QBasis (V × E) Bool W → ℂ :=
  fun p => Sum.elim φ 0 (up_tq V E W p)

/-- A block-diagonal operator acts on transported states through its first block. -/
private lemma up_blk_mulVec_emb (A : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ)
    (B : Matrix (up_Cmp V E W) (up_Cmp V E W) ℂ) (φ : QBasis V Bool W → ℂ) :
    up_blk A B *ᵥ up_emb φ = up_emb (A *ᵥ φ) := by
  have h : up_emb (E := E) φ ∘ (up_tq V E W).symm = Sum.elim φ 0 := by
    funext q
    simp [up_emb]
  funext p
  rw [up_blk, Matrix.submatrix_mulVec_equiv, Function.comp_apply, h, Matrix.fromBlocks_mulVec,
    up_emb]
  rcases up_tq V E W p with q | d
  · simp
  · simp

/-- Transport keeps the norm. -/
private lemma up_qNorm_emb (φ : QBasis V Bool W → ℂ) : qNorm (up_emb (E := E) φ) = qNorm φ := by
  rw [qNorm, qNorm, qNormSq_def, qNormSq_def]
  congr 1
  rw [← Equiv.sum_comp (up_tq V E W).symm, Fintype.sum_sum_type]
  simp [up_emb]

/-- Transport is linear. -/
private lemma up_emb_sub_smul (φ ψ : QBasis V Bool W → ℂ) (c : ℂ) :
    up_emb (E := E) φ - c • up_emb ψ = up_emb (φ - c • ψ) := by
  funext p
  simp only [up_emb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases up_tq V E W p with q | d
  · simp
  · simp

/-- A transported basis vector. -/
private lemma up_emb_qBasis (q : QBasis V Bool W) :
    up_emb (E := E) (qBasis q) = qBasis ((up_tq V E W).symm (Sum.inl q)) := by
  funext p
  have key : (p = (up_tq V E W).symm (Sum.inl q)) ↔ (up_tq V E W p = Sum.inl q) :=
    Equiv.eq_symm_apply _
  simp only [up_emb, qBasis_apply, key]
  rcases up_tq V E W p with q' | d
  · simp [qBasis_apply]
  · simp

/-- The oracle entries. -/
private lemma up_oracleMat_apply {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → Bool)
    (i j : QBasis ι Bool W) : oracleMat a i j = if oracleMap a i = j then 1 else 0 := by
  rw [← up_mulVec_qBasis_apply (oracleMat a) i j, oracleMat_mulVec_apply, qBasis_apply]

/-- The copied oracle on the transported part is the original oracle. -/
private lemma up_oracleMap_inl (x : V → Bool) (q : QBasis V Bool W) :
    oracleMap (fun p : V × E => x p.1) ((up_tq V E W).symm (Sum.inl q))
      = (up_tq V E W).symm (Sum.inl (oracleMap x q)) := by
  obtain ⟨_ | v, t, w⟩ := q <;> rfl

/-- The copied oracle keeps the rest. -/
private lemma up_oracleMap_inr (x : V → Bool) (d : up_Cmp V E W) :
    oracleMap (fun p : V × E => x p.1) ((up_tq V E W).symm (Sum.inr d))
      = (up_tq V E W).symm
          (Sum.inr (d.1, d.2.1, Equiv.swap none (some (x d.1)) d.2.2.1, d.2.2.2)) := by
  obtain ⟨v, e, t, w⟩ := d
  rfl

/-- The copied oracle on the rest of the basis. -/
private def up_Oc (x : V → Bool) : Matrix (up_Cmp V E W) (up_Cmp V E W) ℂ :=
  (oracleMat (W := W) (fun p : V × E => x p.1)).submatrix
    (fun d => (up_tq V E W).symm (Sum.inr d)) (fun d => (up_tq V E W).symm (Sum.inr d))

/-- **The copied oracle is block diagonal**, with the original oracle on the transported part. -/
private lemma up_oracle_blk (x : V → Bool) :
    oracleMat (W := W) (fun p : V × E => x p.1) = up_blk (oracleMat x) (up_Oc x) := by
  have h : (oracleMat (W := W) (fun p : V × E => x p.1)).submatrix (up_tq V E W).symm
      (up_tq V E W).symm = Matrix.fromBlocks (oracleMat x) 0 0 (up_Oc x) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, up_oracleMat_apply,
        up_oracleMap_inl, (up_tq V E W).symm.apply_eq_iff_eq, Sum.inl.injEq]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, up_oracleMat_apply,
        up_oracleMap_inl, (up_tq V E W).symm.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, up_oracleMat_apply,
        up_oracleMap_inr, (up_tq V E W).symm.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        Matrix.zero_apply]
    · rfl
  rw [up_blk, ← h, Matrix.submatrix_submatrix]
  simp

/-- **The index transport** of a routine over `V` to the copied labels `V × E`: each step acts
on the transported part, the rest is left alone. Same length. -/
private def up_trR (R : QRoutine V Bool W) : QRoutine (V × E) Bool W where
  len := R.len
  step t := up_blk (R.step t) 1
  step_unitary t := up_blk_mem (R.step_unitary t) one_mem_qUnitary

/-- The transported routine is block diagonal on the copied input. -/
private lemma up_trR_runUpto (R : QRoutine V Bool W) (x : V → Bool) (t : ℕ) :
    (up_trR (E := E) R).runUpto (fun p : V × E => x p.1) t
      = up_blk (R.runUpto x t) (up_Oc x ^ t) := by
  induction t with
  | zero =>
      rw [QRoutine.runUpto_zero, QRoutine.runUpto_zero, pow_zero]
      rfl
  | succ t ih =>
      rw [QRoutine.runUpto_succ, QRoutine.runUpto_succ, ih, up_oracle_blk, up_blk_mul,
        show (up_trR (E := E) R).step (t + 1) = up_blk (R.step (t + 1)) 1 from rfl, up_blk_mul,
        one_mul, pow_succ']

/-- **The transported routine runs as the original on transported states.** -/
private lemma up_trR_run_emb (R : QRoutine V Bool W) (x : V → Bool) (φ : QBasis V Bool W → ℂ) :
    (up_trR (E := E) R).run (fun p : V × E => x p.1) *ᵥ up_emb φ = up_emb (R.run x *ᵥ φ) := by
  rw [QRoutine.run, up_trR_runUpto, up_blk_mulVec_emb]
  rfl

/-- Blank query registers, on a basis with any index and workspace. -/
private def up_qb {ι : Type} (W : Type) : QBasis ι Bool W → Bool :=
  fun q => decide (q.1 = none ∧ q.2.1 = none)

/-- The blank-query projector is block diagonal, zero on the rest. -/
private lemma up_flag_blk :
    flagProj (up_qb (ι := V × E) W) = up_blk (flagProj (up_qb (ι := V) W)) 0 := by
  rw [up_blk, flagProj, flagProj, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
    Matrix.submatrix_diagonal_equiv]
  congr 1
  funext p
  obtain ⟨_ | ⟨v, e⟩, t, w⟩ := p
  · simp [up_tq, up_qb]
  · by_cases h : e = default
    · subst h
      simp [up_tq, up_qb]
    · simp [up_tq, up_qb, h]

/-- **The transported routine keeps blank query registers** whenever the original does. -/
private lemma up_trR_comm (R : QRoutine V Bool W) (x : V → Bool)
    (h : R.run x * flagProj (up_qb W) = flagProj (up_qb W) * R.run x) :
    (up_trR (E := E) R).run (fun p : V × E => x p.1) * flagProj (up_qb W)
      = flagProj (up_qb W) * (up_trR (E := E) R).run (fun p : V × E => x p.1) := by
  rw [QRoutine.run, up_trR_runUpto, up_flag_blk, up_blk_mul, up_blk_mul, mul_zero, zero_mul]
  exact congrArg (fun M => up_blk M 0) h

/-- A label state over the copied labels, query registers blank: `∑_w m_w |none, none, some w⟩`. -/
private def up_tlabel (m : V → ℂ) : QBasis (V × E) Bool (Option V) → ℂ := fun p =>
  if p.1 = none ∧ p.2.1 = none then (match p.2.2 with | some w => m w | none => 0) else 0

/-- A transported label state. -/
private lemma up_emb_labelVec (m : V → ℂ) : up_emb (E := E) (labelVec m) = up_tlabel m := by
  funext p
  obtain ⟨_ | ⟨v, e⟩, t, w⟩ := p
  · simp only [up_emb, up_tq, labelVec, up_tlabel, Equiv.coe_fn_mk, Sum.elim_inl, true_and]
    split_ifs <;> rfl
  · by_cases h : e = default
    · subst h
      simp [up_emb, up_tq, labelVec, up_tlabel]
    · simp [up_emb, up_tq, up_tlabel, h]

end UpTransport

/-! ## The split of the update register -/

section UpSplit

variable {E : Type} [Fintype E] [DecidableEq E] [Inhabited E] {s : ℕ}

/-- The environment of the lifted preparation: `inl (u, (y', j'))` for the neighbour slot
`some (y', j', z')`, and `inr (y, j)` for the blank slot of `u = (y, j, z)`. -/
private abbrev up_D (V : Type) (s : ℕ) : Type :=
  (ListConf V s × ((Fin s → Option V) × Fin s)) ⊕ ((Fin s → Option V) × Fin s)

/-- The basis of the update register over the copied labels. -/
private abbrev up_QB (V E : Type) (s : ℕ) : Type :=
  QBasis (V × E) Bool (ListConf V s × Option (ListConf V s))

/-- The workspace split: the label is the neighbour's scratch (that of `u` when the neighbour
slot is blank), the rest is the environment. -/
private def up_ew (V : Type) (s : ℕ) :
    ListConf V s × Option (ListConf V s) ≃ Option V × up_D V s where
  toFun w := match w with
    | (u, some (y', j', z')) => (z', Sum.inl (u, (y', j')))
    | ((y, j, z), none) => (z, Sum.inr (y, j))
  invFun d := match d with
    | (z, Sum.inl (u, (y', j'))) => (u, some (y', j', z))
    | (z, Sum.inr (y, j)) => ((y, j, z), none)
  left_inv := by rintro ⟨⟨y, j, z⟩, _ | ⟨y', j', z'⟩⟩ <;> rfl
  right_inv := by rintro ⟨z, ⟨u, y', j'⟩ | ⟨y, j⟩⟩ <;> rfl

/-- **The split of the update basis**: query registers and the label into the system, the rest
into the environment. -/
private def up_e (V E : Type) (s : ℕ) :
    up_QB V E s ≃ QBasis (V × E) Bool (Option V) × up_D V s where
  toFun p := ((p.1, p.2.1, (up_ew V s p.2.2).1), (up_ew V s p.2.2).2)
  invFun q := (q.1.1, q.1.2.1, (up_ew V s).symm (q.1.2.2, q.2))
  left_inv := by rintro ⟨k, t, w⟩; simp
  right_inv := by rintro ⟨⟨k, t, z⟩, d⟩; simp

/-- The split is oracle-compatible. -/
private lemma up_e_compat : OracleCompat (up_e V E s) := by
  rintro a ⟨_ | i, t, w⟩ <;> rfl

/-- The blank-query flag of the update register is the system's. -/
private lemma up_flag_split (φ : QBasis (V × E) Bool (Option V) → ℂ) (ξ : up_D V s → ℂ) :
    flagProj (QbSys (ι := V × E) (σ := Bool) (V := ListConf V s)) *ᵥ splitVec (up_e V E s) φ ξ
      = splitVec (up_e V E s) (flagProj (up_qb (Option V)) *ᵥ φ) ξ := by
  funext p
  simp only [flagProj_mulVec, goodPart_apply, splitVec_apply]
  rw [show QbSys p = up_qb (Option V) (up_e V E s p).1 from rfl]
  by_cases h : up_qb (Option V) (up_e V E s p).1 = true <;> simp [h]

/-- The lifted routine on split states. -/
private lemma up_lift_run_split (K : QRoutine (V × E) Bool (Option V)) (a : V × E → Bool)
    (φ : QBasis (V × E) Bool (Option V) → ℂ) (ξ : up_D V s → ℂ) :
    (K.kronLift (up_e V E s)).run a *ᵥ splitVec (up_e V E s) φ ξ
      = splitVec (up_e V E s) (K.run a *ᵥ φ) ξ :=
  QRoutine.kronLift_runUpto_splitVec up_e_compat K a K.len φ ξ

/-- **The lifted routine keeps blank query registers** whenever the routine does. -/
private lemma up_lift_comm (K : QRoutine (V × E) Bool (Option V)) (a : V × E → Bool)
    (hK : K.run a * flagProj (up_qb (Option V)) = flagProj (up_qb (Option V)) * K.run a) :
    (K.kronLift (up_e V E s)).run a * flagProj QbSys
      = flagProj QbSys * (K.kronLift (up_e V E s)).run a := by
  refine matrix_ext_of_mulVec_qBasis fun r => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, up_qBasis_split (up_e V E s) r,
    up_flag_split, up_lift_run_split, up_lift_run_split, up_flag_split, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hK]

/-- The environment after the first step: `(1/√s) ∑_{j'} |inl (u, (y[j + j' ↦ none], j'))⟩`. -/
private noncomputable def up_xi (u : ListConf V s) : up_D V s → ℂ := fun d =>
  match d with
  | Sum.inl (u', (y', j')) =>
      if u' = u ∧ y' = Function.update u.1 (u.2.1 + j') none then ((1 / Real.sqrt s : ℝ) : ℂ)
      else 0
  | Sum.inr _ => 0

/-- The environment is a unit vector. -/
private lemma up_qNormSq_xi (hs : 0 < s) (u : ListConf V s) : qNormSq (up_xi u) = 1 := by
  rw [qNormSq_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [up_xi, Complex.normSq_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp), Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [true_and, apply_ite Complex.normSq, Complex.normSq_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Complex.normSq_ofReal]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  field_simp
  rw [Real.sq_sqrt hs'.le]

/-- A split state with environment `ξ_u` lives on query registers read by `φ`, vertex `u`, and a
filled neighbour slot. -/
private lemma up_split_xi_supp (φ : QBasis (V × E) Bool (Option V) → ℂ) (u : ListConf V s)
    (p : up_QB V E s) (h : splitVec (up_e V E s) φ (up_xi u) p ≠ 0) :
    φ (p.1, p.2.1, (up_ew V s p.2.2).1) ≠ 0 ∧ p.2.2.1 = u ∧ p.2.2.2 ≠ none := by
  obtain ⟨k, t, u', _ | ⟨y', j', z'⟩⟩ := p
  · simp [splitVec_apply, up_e, up_ew, up_xi] at h
  · simp only [splitVec_apply, up_e, up_ew, up_xi, Equiv.coe_fn_mk] at h
    refine ⟨left_ne_zero_of_mul h, ?_, by simp⟩
    by_contra hu
    simp [hu] at h

/-- The blank system state over the copied labels. -/
private def up_b0 : QBasis (V × E) Bool (Option V) := (none, none, none)

/-- The target of the first step: `splitVec e |blank⟩ ξ_u`. -/
private noncomputable def up_nb (u : ListConf V s) : up_QB V E s → ℂ :=
  splitVec (up_e V E s) (qBasis up_b0) (up_xi u)

/-- The target of the first step has norm one. -/
private lemma up_qNormSq_nb (hs : 0 < s) (u : ListConf V s) :
    qNormSq (up_nb (E := E) u) = 1 := by
  rw [up_nb, qNormSq_splitVec, qNormSq_qBasis, up_qNormSq_xi hs, one_mul]

/-- The target of the first step vanishes on blank neighbour slots. -/
private lemma up_nb_vertE (u v : ListConf V s) :
    up_nb (E := E) u (vertE v) = 0 := by
  simp [up_nb, splitVec_apply, up_e, up_ew, up_xi, vertE]

/-- The reflection vector `(|u⟩ + nb_u)/√2` of the first step. -/
private noncomputable def up_psi (u : ListConf V s) : up_QB V E s → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (qBasis (vertE u) + up_nb u)

/-- The reflection vector lives on blank query registers and vertex `u`. -/
private lemma up_psi_supp (u : ListConf V s) (p : up_QB V E s) (h : up_psi u p ≠ 0) :
    p.1 = none ∧ p.2.1 = none ∧ p.2.2.1 = u := by
  have h' : qBasis (vertE u) p + up_nb (E := E) u p ≠ 0 := by
    intro h0
    apply h
    simp only [up_psi, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h0, mul_zero]
  by_cases hv : p = vertE u
  · subst hv
    exact ⟨rfl, rfl, rfl⟩
  · have hnb : up_nb (E := E) u p ≠ 0 := by
      intro h0
      apply h'
      simp [hv, h0]
    obtain ⟨h1, h2, -⟩ := up_split_xi_supp _ u p hnb
    have hb : (p.1, p.2.1, (up_ew V s p.2.2).1) = up_b0 (E := E) := by
      by_contra hne
      simp [hne] at h1
    simp only [up_b0, Prod.mk.injEq] at hb
    exact ⟨hb.1, hb.2.1, h2⟩

/-- `(1/√2)² = 1/2`. -/
private lemma up_half : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- The reflection vector is a unit vector. -/
private lemma up_isQState_psi (hs : 0 < s) (u : ListConf V s) : IsQState (up_psi (E := E) u) := by
  rw [IsQState, up_psi, qNormSq_smul, qNormSq_add, qNormSq_qBasis, up_qNormSq_nb hs,
    qInner_qBasis_left, up_nb_vertE, Complex.normSq_ofReal, Complex.zero_re, div_mul_div_comm,
    one_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Reflection vectors of different vertices are orthogonal. -/
private lemma up_qInner_psi_ne {u v : ListConf V s} (huv : u ≠ v) :
    qInner (up_psi (E := E) u) (up_psi v) = 0 := by
  rw [qInner_def]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hu : up_psi (E := E) u p = 0
  · simp [hu]
  · have hv : up_psi (E := E) v p = 0 := by
      by_contra hv
      exact huv ((up_psi_supp u p hu).2.2.symm.trans (up_psi_supp v p hv).2.2)
    simp [hv]

/-- The overlap of a reflection vector with a vertex. -/
private lemma up_qInner_psi_vertE (u v : ListConf V s) :
    qInner (up_psi (E := E) v) (qBasis (vertE u))
      = if v = u then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  rw [← qInner_conj, qInner_qBasis_left, up_psi, Pi.smul_apply, Pi.add_apply, up_nb_vertE,
    add_zero, qBasis_apply, smul_eq_mul]
  by_cases h : v = u
  · subst h
    simp [Complex.conj_ofReal]
  · have : vertE (ι := V × E) (σ := Bool) u ≠ vertE v := fun h' => h (vertE_injective h').symm
    simp [h, this]

/-- The reflection vector is fixed by the blank-query projector. -/
private lemma up_flag_psi (u : ListConf V s) :
    flagProj (QbSys (ι := V × E) (σ := Bool) (V := ListConf V s)) *ᵥ up_psi u = up_psi u := by
  funext p
  rw [flagProj_mulVec, goodPart_apply]
  by_cases h : up_psi (E := E) u p = 0
  · simp [h]
  · obtain ⟨h1, h2, -⟩ := up_psi_supp u p h
    simp [QbSys, h1, h2]

/-- The projector of the first step: `∑_u |ψ_u⟩⟨ψ_u|`. -/
private noncomputable def up_P (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Inhabited E] (s : ℕ) : Matrix (up_QB V E s) (up_QB V E s) ℂ :=
  ∑ u : ListConf V s, ketbra (up_psi (E := E) u)

/-- The projector of the first step is a projector. -/
private lemma up_P_proj (hs : 0 < s) : IsQProjector (up_P V E s) := by
  refine ⟨?_, ?_⟩
  · rw [up_P, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun u _ => (isQProjector_ketbra (up_isQState_psi hs u)).1
  · rw [up_P, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · exact (isQProjector_ketbra (up_isQState_psi hs u)).2
    · intro v _ hv
      rw [ketbra, ketbra, Matrix.vecMulVec_mul_vecMulVec]
      have h0 : star (up_psi (E := E) u) ⬝ᵥ up_psi v = 0 := up_qInner_psi_ne (Ne.symm hv)
      rw [h0, zero_smul]
      ext p q
      simp [Matrix.vecMulVec_apply]
    · simp

/-- **The first step** `B₁`: the reflection about the range of `up_P`. -/
private noncomputable def up_B1 (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Inhabited E] (s : ℕ) : Matrix (up_QB V E s) (up_QB V E s) ℂ :=
  qRefl (up_P V E s)

/-- The first step is unitary. -/
private lemma up_B1_mem (hs : 0 < s) :
    up_B1 V E s ∈ Matrix.unitaryGroup (up_QB V E s) ℂ :=
  qRefl_mem_unitaryGroup (up_P_proj hs)

/-- **The first step maps the vertex `u` to `splitVec e |blank⟩ ξ_u`.** -/
private lemma up_B1_vertE (u : ListConf V s) :
    up_B1 V E s *ᵥ qBasis (vertE u) = up_nb u := by
  rw [up_B1, qRefl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, up_P,
    Matrix.sum_mulVec]
  simp only [ketbra_mulVec, up_qInner_psi_vertE, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [up_psi, smul_smul, smul_smul, show (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 by rw [mul_assoc, up_half]; norm_num, one_smul,
    add_sub_cancel_left]

/-- The first step keeps blank query registers. -/
private lemma up_B1_comm :
    up_B1 V E s * flagProj QbSys = flagProj QbSys * up_B1 V E s := by
  have hP : Commute (up_P V E s) (flagProj QbSys) :=
    Commute.sum_left _ _ _ fun u _ => up_commute_ketbra (flagProj_conjTranspose _) (up_flag_psi u)
  exact ((hP.smul_left (2 : ℂ)).sub_left (Commute.one_left _)).eq

/-- The third step's map: swap the neighbour's entry `u.j + j'` with its scratch, controlled on
the vertex `u`. -/
private def up_b2Map : up_QB V E s → up_QB V E s := fun p => match p with
  | (k, t, (u, some (y', j', z'))) =>
      (k, t, (u, some (Function.update y' (u.2.1 + j') z', j', y' (u.2.1 + j'))))
  | (k, t, (u, none)) => (k, t, (u, none))

/-- The third step's map is an involution. -/
private lemma up_b2Map_involutive :
    Function.Involutive (up_b2Map (V := V) (E := E) (s := s)) := by
  rintro ⟨k, t, u, _ | ⟨y', j', z'⟩⟩
  · rfl
  · simp [up_b2Map]

/-- **The third step** `B₂`, a free permutation. -/
private def up_B2 (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Inhabited E] (s : ℕ) : Matrix (up_QB V E s) (up_QB V E s) ℂ :=
  qPerm (Function.Involutive.toPerm _ (up_b2Map_involutive (V := V) (E := E) (s := s)))

/-- The third step is unitary. -/
private lemma up_B2_mem : up_B2 V E s ∈ Matrix.unitaryGroup (up_QB V E s) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The third step on vectors. -/
private lemma up_B2_mulVec_apply (ψ : up_QB V E s → ℂ) (p : up_QB V E s) :
    (up_B2 V E s *ᵥ ψ) p = ψ (up_b2Map p) := by
  rw [up_B2, qPerm_mulVec_apply]
  rfl

/-- The third step keeps blank query registers. -/
private lemma up_B2_comm :
    up_B2 V E s * flagProj QbSys = flagProj QbSys * up_B2 V E s :=
  up_qPerm_comm _ _ fun p => by obtain ⟨k, t, u, _ | ⟨y', j', z'⟩⟩ := p <;> rfl

/-- The swap of the two sides: `(u, some v) ↦ (v, some u)`. -/
private def up_swMap : up_QB V E s → up_QB V E s := fun p => match p with
  | (k, t, (u, some v)) => (k, t, (v, some u))
  | (k, t, (u, none)) => (k, t, (u, none))

/-- The swap of the two sides is an involution. -/
private lemma up_swMap_involutive :
    Function.Involutive (up_swMap (V := V) (E := E) (s := s)) := by
  rintro ⟨k, t, u, _ | v⟩ <;> rfl

/-- **The swap of the two sides**, a free permutation. -/
private def up_Sw (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Inhabited E] (s : ℕ) : Matrix (up_QB V E s) (up_QB V E s) ℂ :=
  qPerm (Function.Involutive.toPerm _ (up_swMap_involutive (V := V) (E := E) (s := s)))

/-- The swap of the two sides is unitary. -/
private lemma up_Sw_mem : up_Sw V E s ∈ Matrix.unitaryGroup (up_QB V E s) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The swap of the two sides on vectors. -/
private lemma up_Sw_mulVec_apply (ψ : up_QB V E s → ℂ) (p : up_QB V E s) :
    (up_Sw V E s *ᵥ ψ) p = ψ (up_swMap p) := by
  rw [up_Sw, qPerm_mulVec_apply]
  rfl

/-- The swap of the two sides keeps blank query registers. -/
private lemma up_Sw_comm :
    up_Sw V E s * flagProj QbSys = flagProj QbSys * up_Sw V E s :=
  up_qPerm_comm _ _ fun p => by obtain ⟨k, t, u, _ | v⟩ := p <;> rfl

/-- The swap of the two sides turns the ideal row of `v` into the ideal reversed row. -/
private lemma up_Sw_idealRowA (Q : WalkChain (ListConf V s)) (v : ListConf V s) :
    up_Sw V E s *ᵥ idealRowA Q v = idealRowB Q v := by
  funext p
  obtain ⟨k, t, a, _ | b⟩ := p
  · rw [up_Sw_mulVec_apply, show up_swMap (V := V) (E := E) (s := s) (k, t, (a, none))
      = (k, t, (a, none)) from rfl]
    simp [idealRowA, idealRowB]
  · rw [up_Sw_mulVec_apply, show up_swMap (V := V) (E := E) (s := s) (k, t, (a, some b))
      = (k, t, (b, some a)) from rfl]
    simp [idealRowA, idealRowB]

/-- **The prepared label, swapped into place, is the ideal row** of the refresh chain. -/
private lemma up_B2_target (B : Finset V) (x : V → Bool) (Q : WalkChain (ListConf V s))
    (hQ : Q.P = listP B x) (u : ListConf V s) :
    up_B2 V E s *ᵥ splitVec (up_e V E s) (up_emb (labelVec (markedLabelState B x))) (up_xi u)
      = idealRowA Q u := by
  rw [up_emb_labelVec]
  funext p
  rw [up_B2_mulVec_apply]
  obtain ⟨k, t, u', _ | ⟨y', j', z'⟩⟩ := p
  · rw [show up_b2Map (V := V) (E := E) (s := s) (k, t, (u', none)) = (k, t, (u', none)) from rfl,
      splitVec_apply, show up_e V E s (k, t, (u', none))
        = ((k, t, u'.2.2), Sum.inr (u'.1, u'.2.1)) from rfl]
    simp [up_xi, idealRowA]
  rw [show up_b2Map (V := V) (E := E) (s := s) (k, t, (u', some (y', j', z')))
      = (k, t, (u', some (Function.update y' (u'.2.1 + j') z', j', y' (u'.2.1 + j')))) from rfl,
    splitVec_apply, show up_e V E s
        (k, t, (u', some (Function.update y' (u'.2.1 + j') z', j', y' (u'.2.1 + j'))))
      = ((k, t, y' (u'.2.1 + j')),
          Sum.inl (u', (Function.update y' (u'.2.1 + j') z', j'))) from rfl]
  simp only [up_xi, idealRowA, hQ, listP]
  by_cases hu : u' = u
  swap
  · simp [hu]
  subst hu
  by_cases hkt : k = none ∧ t = none
  swap
  · simp [up_tlabel, hkt]
  obtain ⟨rfl, rfl⟩ := hkt
  by_cases hcond : z' = none ∧ ∃ w ∈ markedIn B x, y' = Function.update u'.1 (u'.2.1 + j') (some w)
  · obtain ⟨rfl, w, hw, rfl⟩ := hcond
    have hex : ∃ w' ∈ markedIn B x, Function.update u'.1 (u'.2.1 + j') (some w)
        = Function.update u'.1 (u'.2.1 + j') (some w') := ⟨w, hw, rfl⟩
    simp only [up_tlabel, markedLabelState, hw, hex, Function.update_self, Function.update_idem,
      and_self, ↓reduceIte]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div, one_div, one_div, Real.sqrt_inv, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv,
      mul_comm]
  · simp only [hcond, ↓reduceIte, Real.sqrt_zero, Complex.ofReal_zero, true_and]
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    have hy : Function.update y' (u'.2.1 + j') z' = Function.update u'.1 (u'.2.1 + j') none := by
      by_contra hy
      simp [hy] at h2
    rcases hyc : y' (u'.2.1 + j') with _ | w
    · simp [up_tlabel, hyc] at h1
    · have hw : w ∈ markedIn B x := by
        by_contra hw
        simp [up_tlabel, hyc, markedLabelState, hw] at h1
      apply hcond
      refine ⟨by simpa using congrFun hy (u'.2.1 + j'), w, hw, ?_⟩
      funext i
      by_cases hi : i = u'.2.1 + j'
      · subst hi
        simp [hyc]
      · simpa [hi] using congrFun hy i

/-- **The update `A`**: the first step, the lifted preparation `K`, the third step. -/
private noncomputable def up_updA (hs : 0 < s) (K : QRoutine (V × E) Bool (Option V)) :
    QRoutine (V × E) Bool (ListConf V s × Option (ListConf V s)) :=
  ((QRoutine.ofUnitary (up_B1 V E s) (up_B1_mem hs)).comp (K.kronLift (up_e V E s))).comp
    (QRoutine.ofUnitary (up_B2 V E s) up_B2_mem)

/-- The update `A` as an operator. -/
private lemma up_updA_run (hs : 0 < s) (K : QRoutine (V × E) Bool (Option V))
    (a : V × E → Bool) :
    (up_updA hs K).run a = up_B2 V E s * ((K.kronLift (up_e V E s)).run a * up_B1 V E s) := by
  rw [up_updA, QRoutine.comp_run, QRoutine.comp_run, QRoutine.ofUnitary_run,
    QRoutine.ofUnitary_run]

/-- **The rows of the update `A`** live on blank query registers, vertex `u`, and a filled
neighbour slot, whenever `K` keeps blank query registers. -/
private lemma up_rowA_supp (hs : 0 < s) (K : QRoutine (V × E) Bool (Option V))
    (a : V × E → Bool)
    (hK : K.run a * flagProj (up_qb (Option V)) = flagProj (up_qb (Option V)) * K.run a)
    (u : ListConf V s) :
    SuppIn {q | QbSys q = true ∧ q.2.2.1 = u ∧ q.2.2.2 ≠ none}
      ((up_updA hs K).run a *ᵥ qBasis (vertE u)) := by
  rw [up_updA_run, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, up_B1_vertE, up_nb,
    up_lift_run_split]
  have hφ : flagProj (up_qb (Option V)) *ᵥ (K.run a *ᵥ qBasis (up_b0 (E := E)))
      = K.run a *ᵥ qBasis up_b0 := by
    rw [Matrix.mulVec_mulVec, ← hK, ← Matrix.mulVec_mulVec, up_flagProj_qBasis]
    simp [up_qb, up_b0]
  intro q hq
  rw [up_B2_mulVec_apply] at hq
  obtain ⟨h1, h2, h3⟩ := up_split_xi_supp _ u _ hq
  have hqb : up_qb (Option V) ((up_b2Map q).1, (up_b2Map q).2.1,
      (up_ew V s (up_b2Map q).2.2).1) = true := by
    by_contra hne
    apply h1
    rw [← hφ, flagProj_mulVec, goodPart_apply]
    simp [hne]
  obtain ⟨k, t, u', _ | ⟨y', j', z'⟩⟩ := q
  · exact (h3 rfl).elim
  · exact ⟨hqb, h2, by simp⟩

/-- **The rows of the update `B`** live on blank query registers and neighbour slot `some u`. -/
private lemma up_Sw_supp (G : up_QB V E s → ℂ) (u : ListConf V s)
    (hG : SuppIn {q | QbSys q = true ∧ q.2.2.1 = u ∧ q.2.2.2 ≠ none} G) :
    SuppIn {q | QbSys q = true ∧ q.2.2.2 = some u} (up_Sw V E s *ᵥ G) := by
  intro q hq
  rw [up_Sw_mulVec_apply] at hq
  obtain ⟨h1, h2, h3⟩ := hG _ hq
  obtain ⟨k, t, a, _ | b⟩ := q
  · exact (h3 rfl).elim
  · exact ⟨h1, congrArg some h2⟩

end UpSplit

/-- The update routines over `V × E` for any finite pointed `E`: lengths,
structure on every input, and rows within `η` of `c` times the ideal rows on every input with
`r ≤ 2r̂ ≤ 4r`, for one common phase `c`. -/
private theorem up_lw_update (B : Finset V) {s rh : ℕ} (hs : 0 < s) (hr : 0 < rh)
    {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E] :
    ∃ updA updB : QRoutine (V × E) Bool (ListConf V s × Option (ListConf V s)),
      updA.len ≤ prepBudget B.card rh η ∧ updB.len ≤ prepBudget B.card rh η ∧
      ∀ x : V → Bool,
        updA.run (fun p => x p.1) * flagProj QbSys = flagProj QbSys * updA.run (fun p => x p.1) ∧
        updB.run (fun p => x p.1) * flagProj QbSys = flagProj QbSys * updB.run (fun p => x p.1) ∧
        (∀ u, SuppIn {q | QbSys q = true} (updA.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        (∀ u, SuppIn {q | QbSys q = true} (updB.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        (∀ u, SuppIn {q | q.2.2.1 = u} (updA.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        (∀ u, SuppIn {q | q.2.2.2 = some u} (updB.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        ((markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
          ∃ c : ℂ, ‖c‖ = 1 ∧
            ∀ Q : WalkChain (ListConf V s), Q.P = listP B x →
              (∀ u, qNorm (updA.run (fun p => x p.1) *ᵥ qBasis (vertE u) - c • idealRowA Q u)
                ≤ η) ∧
              (∀ v, qNorm (updB.run (fun p => x p.1) *ᵥ qBasis (vertE v) - c • idealRowB Q v)
                ≤ η)) := by
  obtain ⟨R, hRlen, hRcomm, hRclose⟩ := exists_coherentPrep_blank B hr hη0 hη1
  have hK : ∀ x : V → Bool, (up_trR (E := E) R).run (fun p => x p.1) * flagProj (up_qb (Option V))
      = flagProj (up_qb (Option V)) * (up_trR (E := E) R).run (fun p => x p.1) :=
    fun x => up_trR_comm R x (hRcomm x)
  have hrun : ∀ x : V → Bool,
      ((up_updA hs (up_trR (E := E) R)).comp
        (QRoutine.ofUnitary (up_Sw V E s) up_Sw_mem)).run (fun p => x p.1)
        = up_Sw V E s * (up_updA hs (up_trR (E := E) R)).run (fun p => x p.1) := fun x => by
    rw [QRoutine.comp_run, QRoutine.ofUnitary_run]
  refine ⟨up_updA hs (up_trR (E := E) R),
    (up_updA hs (up_trR (E := E) R)).comp (QRoutine.ofUnitary (up_Sw V E s) up_Sw_mem),
    by simpa [up_updA, up_trR] using hRlen, by simpa [up_updA, up_trR] using hRlen,
    fun x => ?_⟩
  have hrowA := fun u => up_rowA_supp hs (up_trR (E := E) R) (fun p => x p.1) (hK x) u
  have hrowB := fun u => up_Sw_supp _ u (hrowA u)
  have hcommA : Commute ((up_updA hs (up_trR (E := E) R)).run (fun p => x p.1))
      (flagProj QbSys) := by
    rw [up_updA_run]
    exact Commute.mul_left up_B2_comm (Commute.mul_left (up_lift_comm _ _ (hK x)) up_B1_comm)
  refine ⟨hcommA.eq, ?_, fun u q hq => (hrowA u q hq).1, fun u q hq => ?_,
    fun u q hq => (hrowA u q hq).2.1, fun u q hq => ?_, fun h1 h2 => ?_⟩
  · have hSw : Commute (up_Sw V E s) (flagProj QbSys) := up_Sw_comm
    rw [hrun]
    exact (Commute.mul_left hSw hcommA).eq
  · rw [hrun, ← Matrix.mulVec_mulVec] at hq
    exact (hrowB u q hq).1
  · rw [hrun, ← Matrix.mulVec_mulVec] at hq
    exact (hrowB u q hq).2
  obtain ⟨c, hc, hcl⟩ := hRclose x h1 h2
  have hA : ∀ Q : WalkChain (ListConf V s), Q.P = listP B x → ∀ u,
      qNorm ((up_updA hs (up_trR (E := E) R)).run (fun p => x p.1) *ᵥ qBasis (vertE u)
        - c • idealRowA Q u) ≤ η := by
    intro Q hQ u
    have h := QRoutine.run_close_sandwich (up_e_compat (V := V) (E := E) (s := s))
      (up_trR (E := E) R) (up_B1 V E s) (up_B2 V E s) (up_B1_mem hs) up_B2_mem (fun p => x p.1)
      (ψ := qBasis up_b0) (t := up_emb (labelVec (markedLabelState B x))) (ξ := up_xi u) c
      (up_B1_vertE u)
    have hxi : qNorm (up_xi u) = 1 := by rw [qNorm, up_qNormSq_xi hs, Real.sqrt_one]
    rw [up_B2_target B x Q hQ u] at h
    rw [up_updA, h, hxi, mul_one,
      show qBasis (up_b0 (V := V) (E := E)) = up_emb (qBasis blankLabel) from
        (up_emb_qBasis (E := E) (W := Option V) blankLabel).symm,
      up_trR_run_emb, up_emb_sub_smul, up_qNorm_emb]
    exact hcl
  refine ⟨c, hc, fun Q hQ => ⟨hA Q hQ, fun v => ?_⟩⟩
  rw [hrun, ← Matrix.mulVec_mulVec, ← up_Sw_idealRowA, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
    qNorm_mulVec up_Sw_mem]
  exact hA Q hQ v


/-! ## Index transport: a routine on labels `V` as a routine on copied labels `V × E` -/

section Transport

variable {E W : Type} [Fintype E] [DecidableEq E] [Inhabited E] [Fintype W] [DecidableEq W]

/-- A basis state is **off the transported sector** when its query index is `some (v, e)` with
`e ≠ default`. -/
private def su_off (p : QBasis (V × E) Bool W) : Bool :=
  match p.1 with
  | some k => decide (k.2 ≠ default)
  | none => false

/-- The forward map of the transport split: the off-sector states are kept, the others are read
as basis states over `V`. -/
private def su_tFwd (p : QBasis (V × E) Bool W) :
    QBasis V Bool W ⊕ {p : QBasis (V × E) Bool W // su_off p = true} :=
  if h : su_off p = true then Sum.inr ⟨p, h⟩ else Sum.inl (p.1.map Prod.fst, p.2.1, p.2.2)

/-- The basis of copied labels splits into the transported copy of the basis of `V` (indices
`none` and `some (v, default)`) and the rest. -/
private def su_tEquiv :
    QBasis (V × E) Bool W ≃ QBasis V Bool W ⊕ {p : QBasis (V × E) Bool W // su_off p = true} where
  toFun := su_tFwd
  invFun q := Sum.elim (fun q' => (q'.1.map (·, default), q'.2.1, q'.2.2)) Subtype.val q
  left_inv p := by
    rcases p with ⟨_ | ⟨v, e⟩, t, w⟩
    · simp [su_tFwd, su_off]
    · by_cases he : e = default
      · subst he
        simp [su_tFwd, su_off]
      · simp [su_tFwd, su_off, he]
  right_inv q := by
    rcases q with ⟨_ | v, t, w⟩ | ⟨p, hp⟩
    · simp [su_tFwd, su_off]
    · simp [su_tFwd, su_off]
    · simp [su_tFwd, hp]

/-- The transport split is its forward map. -/
private lemma su_tEquiv_apply (p : QBasis (V × E) Bool W) : su_tEquiv p = su_tFwd p := rfl

/-- **The transported operator**: `M` on the transported sector, the identity elsewhere. -/
private def su_tMat (M : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ) :
    Matrix (QBasis (V × E) Bool W) (QBasis (V × E) Bool W) ℂ :=
  (Matrix.fromBlocks M 0 0 1).submatrix su_tEquiv su_tEquiv

/-- The transported operator of a unitary is unitary. -/
private lemma su_tMat_mem {M : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (QBasis V Bool W) ℂ) :
    su_tMat (E := E) M ∈ Matrix.unitaryGroup (QBasis (V × E) Bool W) ℂ := by
  have hB : Matrix.fromBlocks M 0 0 (1 : Matrix {p : QBasis (V × E) Bool W // su_off p = true}
      {p : QBasis (V × E) Bool W // su_off p = true} ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [conjTranspose_mul_self_of_unitary hM]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, su_tMat,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    conjTranspose_mul_self_of_unitary hB, Matrix.submatrix_one_equiv]

/-- **The transported vector**: `φ` on the transported sector, zero elsewhere. -/
private def su_tVec (φ : QBasis V Bool W → ℂ) : QBasis (V × E) Bool W → ℂ :=
  fun p => Sum.elim φ 0 (su_tEquiv p)

/-- The forward map on the transported sector. -/
private lemma su_tFwd_of_not {p : QBasis (V × E) Bool W} (h : su_off p = false) :
    su_tFwd p = Sum.inl (p.1.map Prod.fst, p.2.1, p.2.2) := by
  unfold su_tFwd
  rw [dite_eq_right_of_eq_false (by simp [h])]

/-- The forward map off the transported sector. -/
private lemma su_tFwd_of_off {p : QBasis (V × E) Bool W} (h : su_off p = true) :
    su_tFwd p = Sum.inr ⟨p, h⟩ := by
  unfold su_tFwd
  rw [dite_eq_left_of_eq_true (by simp [h])]

/-- The transported vector at an idle index. -/
private lemma su_tVec_none (φ : QBasis V Bool W → ℂ) (t : Option Bool) (w : W) :
    su_tVec (E := E) φ (none, t, w) = φ (none, t, w) := by
  rw [su_tVec, su_tEquiv_apply, su_tFwd_of_not rfl]
  rfl

/-- The transported vector at an index `some (v, default)`. -/
private lemma su_tVec_dflt (φ : QBasis V Bool W → ℂ) (v : V) (t : Option Bool) (w : W) :
    su_tVec (E := E) φ (some (v, default), t, w) = φ (some v, t, w) := by
  rw [su_tVec, su_tEquiv_apply, su_tFwd_of_not (by simp [su_off])]
  rfl

/-- The transported vector vanishes off the transported sector. -/
private lemma su_tVec_off (φ : QBasis V Bool W → ℂ) (v : V) {e : E} (he : e ≠ default)
    (t : Option Bool) (w : W) : su_tVec φ (some (v, e), t, w) = 0 := by
  rw [su_tVec, su_tEquiv_apply, su_tFwd_of_off (by simp [su_off, he])]
  rfl

/-- The transported operator acts on transported vectors as the original. -/
private lemma su_tMat_mulVec (M : Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ)
    (φ : QBasis V Bool W → ℂ) : su_tMat (E := E) M *ᵥ su_tVec φ = su_tVec (M *ᵥ φ) := by
  have h : (su_tVec (E := E) φ) ∘ su_tEquiv.symm = Sum.elim φ 0 := by
    funext q
    simp [su_tVec]
  rw [su_tMat, Matrix.submatrix_mulVec_equiv, h, Matrix.fromBlocks_mulVec]
  funext p
  simp only [su_tVec, Function.comp_apply]
  rcases su_tEquiv p with q | q <;> simp

/-- **The copied oracle on transported vectors** is the original oracle. -/
private lemma su_oracle_mulVec (x : V → Bool) (φ : QBasis V Bool W → ℂ) :
    oracleMat (fun p : V × E => x p.1) *ᵥ su_tVec φ = su_tVec (oracleMat x *ᵥ φ) := by
  funext p
  rcases p with ⟨_ | ⟨v, e⟩, t, w⟩
  · rw [oracleMat_mulVec_apply_none, su_tVec_none, su_tVec_none, oracleMat_mulVec_apply_none]
  · rw [oracleMat_mulVec_apply_some]
    by_cases he : e = default
    · subst he
      rw [su_tVec_dflt, su_tVec_dflt, oracleMat_mulVec_apply_some]
    · rw [su_tVec_off _ _ he, su_tVec_off _ _ he]

/-- **The transported routine**: every step transported, the same length. -/
private def su_tR (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    (R : QRoutine V Bool W) : QRoutine (V × E) Bool W where
  len := R.len
  step t := su_tMat (R.step t)
  step_unitary t := su_tMat_mem (R.step_unitary t)

/-- The transported routine runs as the original on transported vectors. -/
private lemma su_tR_run (R : QRoutine V Bool W) (x : V → Bool) (φ : QBasis V Bool W → ℂ) :
    (su_tR E R).run (fun p => x p.1) *ᵥ su_tVec φ = su_tVec (R.run x *ᵥ φ) := by
  have key : ∀ t, (su_tR E R).runUpto (fun p => x p.1) t *ᵥ su_tVec φ
      = su_tVec (R.runUpto x t *ᵥ φ) := by
    intro t
    induction t with
    | zero => exact su_tMat_mulVec _ _
    | succ t ih =>
        rw [QRoutine.runUpto_succ, QRoutine.runUpto_succ, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ih, su_oracle_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
        exact su_tMat_mulVec _ _
  exact key R.len

/-- Transport is linear. -/
private lemma su_tVec_sub_smul (u v : QBasis V Bool W → ℂ) (c : ℂ) :
    su_tVec (E := E) u - c • su_tVec v = su_tVec (u - c • v) := by
  funext p
  simp only [su_tVec, Pi.sub_apply, Pi.smul_apply]
  rcases su_tEquiv p with q | q <;> simp

/-- Transport keeps the squared norm. -/
private lemma su_qNormSq_tVec (φ : QBasis V Bool W → ℂ) :
    qNormSq (su_tVec (E := E) φ) = qNormSq φ := by
  rw [qNormSq_def, qNormSq_def]
  rw [show (∑ p, Complex.normSq (su_tVec (E := E) φ p))
      = ∑ p, Complex.normSq (Sum.elim φ 0 (su_tEquiv (E := E) (W := W) p)) from rfl,
    Equiv.sum_comp su_tEquiv (fun q => Complex.normSq (Sum.elim φ 0 q)),
    Fintype.sum_sum_type]
  simp

end Transport

/-! ## Stages in sequence -/

section Chain

variable {ι σ W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype W]
  [DecidableEq W]

/-- The stages `0, …, n − 1` in sequence. -/
private def su_chain (st : ℕ → QRoutine ι σ W) : ℕ → QRoutine ι σ W
  | 0 => QRoutine.identity
  | n + 1 => (su_chain st n).comp (st n)

/-- The length of a sequence of stages of length at most `L` each. -/
private lemma su_chain_len_le (st : ℕ → QRoutine ι σ W) {L : ℕ} (h : ∀ k, (st k).len ≤ L)
    (n : ℕ) : (su_chain st n).len ≤ n * L := by
  induction n with
  | zero => simp [su_chain]
  | succ n ih =>
      change (su_chain st n).len + (st n).len ≤ (n + 1) * L
      rw [Nat.succ_mul]
      exact Nat.add_le_add ih (h n)

/-- **Errors add along a sequence of stages**, all with the same phase `c`. -/
private lemma su_chain_close (st : ℕ → QRoutine ι σ W) (a : ι → σ) (φ : ℕ → QBasis ι σ W → ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ} {N : ℕ}
    (h : ∀ k < N, qNorm ((st k).run a *ᵥ φ k - c • φ (k + 1)) ≤ ε) :
    ∀ n ≤ N, qNorm ((su_chain st n).run a *ᵥ φ 0 - c ^ n • φ n) ≤ n * ε := by
  intro n hn
  induction n with
  | zero => simp [su_chain]
  | succ n ih =>
      have h1 := QRoutine.run_comp_close (su_chain st n) (st n) a
        (by rw [norm_pow, hc, one_pow]) (ih (by omega)) (h n (by omega))
      change qNorm (((su_chain st n).comp (st n)).run a *ᵥ φ 0 - c ^ (n + 1) • φ (n + 1))
        ≤ ((n + 1 : ℕ) : ℝ) * ε
      rw [pow_succ]
      push_cast
      linarith

end Chain

/-! ## The configuration register: system and environment -/

section Config

variable {E : Type} [Fintype E] [DecidableEq E] [Inhabited E]

/-- **The split of a configuration**: the query registers and the scratch (the system) against
the list and the position (the environment). -/
private def su_split (E : Type) (s : ℕ) :
    QBasis (V × E) Bool (ListConf V s) ≃
      QBasis (V × E) Bool (Option V) × ((Fin s → Option V) × Fin s) where
  toFun p := ((p.1, p.2.1, p.2.2.2.2), (p.2.2.1, p.2.2.2.1))
  invFun q := (q.1.1, q.1.2.1, (q.2.1, q.2.2, q.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The split is oracle-compatible. -/
private lemma su_split_compat (s : ℕ) : OracleCompat (su_split (V := V) E s) := by
  rintro a ⟨_ | i, t, w⟩ <;> rfl

/-- Swap the scratch with entry `k`. -/
private def su_swapMap {s : ℕ} (k : Fin s) (p : QBasis (V × E) Bool (ListConf V s)) :
    QBasis (V × E) Bool (ListConf V s) :=
  (p.1, p.2.1, (Function.update p.2.2.1 k p.2.2.2.2, p.2.2.2.1, p.2.2.1 k))

/-- Swapping twice is the identity. -/
private lemma su_swapMap_involutive {s : ℕ} (k : Fin s) :
    Function.Involutive (su_swapMap (V := V) (E := E) k) := by
  rintro ⟨i, t, y, j, z⟩
  simp [su_swapMap]

/-- **The free swap** of the scratch with entry `k`. -/
private def su_swap {s : ℕ} (k : Fin s) :
    Matrix (QBasis (V × E) Bool (ListConf V s)) (QBasis (V × E) Bool (ListConf V s)) ℂ :=
  qPerm (Function.Involutive.toPerm _ (su_swapMap_involutive (V := V) (E := E) k))

/-- The swap is unitary. -/
private lemma su_swap_mem {s : ℕ} (k : Fin s) :
    su_swap (V := V) (E := E) k ∈ Matrix.unitaryGroup (QBasis (V × E) Bool (ListConf V s)) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The swap on vectors. -/
private lemma su_swap_mulVec_apply {s : ℕ} (k : Fin s)
    (ψ : QBasis (V × E) Bool (ListConf V s) → ℂ) (p : QBasis (V × E) Bool (ListConf V s)) :
    (su_swap k *ᵥ ψ) p = ψ (su_swapMap k p) := by
  rw [su_swap, qPerm_mulVec_apply]
  rfl

/-- The amplitude of entry `i` after `n` stages: the label state `u` for `i < n`, blank
otherwise. -/
private noncomputable def su_ent (u : V → ℂ) (n i : ℕ) (o : Option V) : ℂ :=
  if i < n then o.elim 0 u else if o = none then 1 else 0

/-- The environment after `n` stages: a uniform position, entry `i` in the state
`su_ent u n i`. -/
private noncomputable def su_env (u : V → ℂ) (s n : ℕ) : (Fin s → Option V) × Fin s → ℂ :=
  fun q => ((1 / Real.sqrt s : ℝ) : ℂ) * ∏ i : Fin s, su_ent u n i (q.1 i)

/-- The blank system: idle query index, blank answer, blank scratch. -/
private def su_blank : QBasis (V × E) Bool (Option V) := (none, none, none)

/-- **The ideal state after `n` stages**: the blank system and the environment `su_env u s n`. -/
private noncomputable def su_ideal (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    (u : V → ℂ) (s n : ℕ) : QBasis (V × E) Bool (ListConf V s) → ℂ :=
  splitVec (su_split E s) (qBasis su_blank) (su_env u s n)

/-- A label state at blank query registers. -/
private lemma su_labelVec_blank (u : V → ℂ) (o : Option V) :
    labelVec u ((none, none, o) : QBasis V Bool (Option V)) = o.elim 0 u := by
  cases o <;> simp [labelVec]

/-- The transported label state. -/
private lemma su_tVec_labelVec (u : V → ℂ) (i : Option (V × E)) (t : Option Bool) (o : Option V) :
    su_tVec (labelVec u) (i, t, o) = if i = none ∧ t = none then o.elim 0 u else 0 := by
  rcases i with _ | ⟨v, e⟩
  · rw [su_tVec_none]
    cases t <;> cases o <;> simp [labelVec]
  · by_cases he : e = default
    · subst he
      rw [su_tVec_dflt]
      simp [labelVec]
    · rw [su_tVec_off _ _ he]
      simp

/-- The blank system is the transported blank label. -/
private lemma su_blank_eq :
    qBasis (su_blank (V := V) (E := E)) = su_tVec (qBasis blankLabel) := by
  funext p
  rcases p with ⟨_ | ⟨v, e⟩, t, w⟩
  · rw [su_tVec_none]
    simp [su_blank, blankLabel]
  · by_cases he : e = default
    · subst he
      rw [su_tVec_dflt]
      simp [su_blank, blankLabel]
    · rw [su_tVec_off _ _ he]
      simp [su_blank]

/-- **The swap after a preparation**: the prepared scratch moves into entry `k`, which was blank,
and the scratch is blank again. -/
private lemma su_swap_split (u : V → ℂ) {s k : ℕ} (hk : k < s) :
    su_swap ⟨k, hk⟩ *ᵥ splitVec (su_split E s) (su_tVec (labelVec u)) (su_env u s k)
      = su_ideal E u s (k + 1) := by
  funext p
  obtain ⟨i, t, y, j, z⟩ := p
  set K : Fin s := ⟨k, hk⟩
  rw [su_swap_mulVec_apply]
  simp only [su_ideal, splitVec_apply, su_swapMap, su_split, Equiv.coe_fn_mk, su_env]
  have h1 : ∏ i' : Fin s, su_ent u k i' (Function.update y K z i')
      = (if z = none then 1 else 0) * ∏ i' ∈ univ.erase K, su_ent u k i' (y i') := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ K), Function.update_self]
    congr 1
    · simp [su_ent, K]
    · refine Finset.prod_congr rfl fun i' hi' => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hi')]
  have h2 : ∏ i' : Fin s, su_ent u (k + 1) i' (y i')
      = (y K).elim 0 u * ∏ i' ∈ univ.erase K, su_ent u k i' (y i') := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ K)]
    congr 1
    · simp [su_ent, K]
    · refine Finset.prod_congr rfl fun i' hi' => ?_
      have hne : (i' : ℕ) ≠ k := fun h => (ne_of_mem_erase hi') (Fin.ext h)
      by_cases hlt : (i' : ℕ) < k
      · simp [su_ent, hlt, show (i' : ℕ) < k + 1 by omega]
      · simp [su_ent, hlt, show ¬ (i' : ℕ) < k + 1 by omega]
  rw [h1, h2, su_tVec_labelVec, qBasis_apply]
  by_cases hb : i = none ∧ t = none
  · obtain ⟨rfl, rfl⟩ := hb
    by_cases hz : z = none
    · subst hz
      simp [su_blank]
      ring
    · simp [su_blank, hz]
  · have hne : ((i, t, z) : QBasis (V × E) Bool (Option V)) ≠ su_blank := by
      rintro ⟨⟩
      exact hb ⟨rfl, rfl⟩
    simp [hb, hne]

/-- Before any stage the list is blank, whatever the label state. -/
private lemma su_env_zero (u : V → ℂ) (s : ℕ) :
    su_env u s 0 = fun q => if q.1 = (fun _ => none) then ((1 / Real.sqrt s : ℝ) : ℂ) else 0 := by
  funext q
  simp only [su_env, su_ent, Nat.not_lt_zero, ↓reduceIte]
  by_cases h : q.1 = fun _ => none
  · simp [h]
  · have : ∃ i, q.1 i ≠ none := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi])]
    simp [h]

/-- The environment before any stage is a unit vector. -/
private lemma su_qNormSq_env_zero (u : V → ℂ) {s : ℕ} (hs : 0 < s) :
    qNormSq (su_env u s 0) = 1 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [su_env_zero, qNormSq_def, Fintype.sum_prod_type]
  simp only [apply_ite Complex.normSq, Complex.normSq_ofReal, Complex.normSq_zero]
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp only [↓reduceIte, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hs'.le]
  · intro y _ hy
    simp [hy]
  · simp

/-- **The environment stays a unit vector** through the stages, for a unit label state. -/
private lemma su_qNormSq_env (u : V → ℂ) (hu : IsQState (labelVec u)) {s : ℕ} (hs : 0 < s) :
    ∀ n ≤ s, qNormSq (su_env u s n) = 1 := by
  intro n hn
  induction n with
  | zero => exact su_qNormSq_env_zero u hs
  | succ n ih =>
      have h := congrArg qNormSq (su_swap_split (E := Unit) u (show n < s by omega))
      rw [qNormSq_mulVec (su_swap_mem _), qNormSq_splitVec, su_qNormSq_tVec, hu, one_mul,
        ih (by omega), su_ideal, qNormSq_splitVec, isQState_qBasis, one_mul] at h
      exact h.symm

/-- The uniform label state over a nonempty set is a unit vector. -/
private lemma su_isQState_labelVec (B : Finset V) (x : V → Bool)
    (hM : 0 < (markedIn B x).card) : IsQState (labelVec (markedLabelState B x)) := by
  have hc : (0 : ℝ) < (markedIn B x).card := by exact_mod_cast hM
  rw [IsQState, qNormSq_def]
  simp only [labelVec, Fintype.sum_prod_type, Fintype.sum_option, markedLabelState]
  simp only [apply_ite Complex.normSq, Complex.normSq_ofReal, Complex.normSq_zero]
  simp only [and_self, ↓reduceIte, reduceCtorEq, and_false, and_true, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hc.le]

/-- The amplitude `√π` of a good configuration: `1/√(s r^s) = (1/√s)(1/√r)^s`. -/
private lemma su_sqrt_amp {s r : ℕ} (hs : 0 < s) (hr : 0 < r) :
    Real.sqrt (1 / ((s : ℝ) * (r : ℝ) ^ s)) = 1 / Real.sqrt s * (1 / Real.sqrt r) ^ s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h1 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs'.le
  have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr'.le
  have e : (1 / Real.sqrt s * (1 / Real.sqrt r) ^ s) * (1 / Real.sqrt s * (1 / Real.sqrt r) ^ s)
      = 1 / (Real.sqrt s * Real.sqrt s) * (1 / (Real.sqrt r * Real.sqrt r)) ^ s := by ring
  rw [e, h1, h2]
  ring

/-- **After `s` stages the ideal state is `√π` on blank query registers.** -/
private lemma su_ideal_final (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hM : 0 < (markedIn B x).card) (Q : WalkChain (ListConf V s)) (hQ : Q.π = listπ B x) :
    su_ideal E (markedLabelState B x) s s = idealPrep Q := by
  funext p
  obtain ⟨i, t, y, j, z⟩ := p
  have hent : ∀ i' : Fin s, su_ent (markedLabelState B x) s i' (y i')
      = (y i').elim 0 (markedLabelState B x) := fun i' => by simp [su_ent, i'.isLt]
  simp only [su_ideal, splitVec_apply, su_split, Equiv.coe_fn_mk, su_env, hent, idealPrep,
    sqrtPiV, WalkChain.r, hQ, listπ, qBasis_apply]
  by_cases hb : i = none ∧ t = none
  · obtain ⟨rfl, rfl⟩ := hb
    by_cases hz : z = none
    · subst hz
      by_cases hg : ∀ i', ∃ w ∈ markedIn B x, y i' = some w
      · have hgood : ListGood B x ((y, j, none) : ListConf V s) := ⟨rfl, hg⟩
        have hval : ∀ i' : Fin s, (y i').elim 0 (markedLabelState B x)
            = ((1 / Real.sqrt (markedIn B x).card : ℝ) : ℂ) := fun i' => by
          obtain ⟨w, hw, hy⟩ := hg i'
          simp [hy, markedLabelState, hw]
        rw [Finset.prod_congr rfl fun i' _ => hval i', Finset.prod_const, card_univ,
          Fintype.card_fin]
        simp only [hgood, ↓reduceIte, and_self]
        rw [su_sqrt_amp hs hM]
        simp [su_blank]
      · have hgood : ¬ ListGood B x ((y, j, none) : ListConf V s) := fun h => hg h.2
        push Not at hg
        obtain ⟨i', hi'⟩ := hg
        have hzero : (y i').elim 0 (markedLabelState B x) = 0 := by
          cases hy : y i' with
          | none => rfl
          | some w =>
              have hw : w ∉ markedIn B x := fun hw => hi' w hw hy
              simp [markedLabelState, hw]
        rw [Finset.prod_eq_zero (mem_univ i') hzero]
        simp [hgood]
    · have hgood : ¬ ListGood B x ((y, j, z) : ListConf V s) := fun h => hz h.1
      simp [su_blank, hz, hgood]
  · have hne : ((i, t, z) : QBasis (V × E) Bool (Option V)) ≠ su_blank := by
      rintro ⟨⟩
      exact hb ⟨rfl, rfl⟩
    simp [hb, hne]

/-- **Stage `k`**: the transported preparation on the scratch, then the free swap of the scratch
into entry `k` (the identity for `k ≥ s`). -/
private noncomputable def su_stage (E : Type) [Fintype E] [DecidableEq E] [Inhabited E] (s : ℕ)
    (R : QRoutine V Bool (Option V)) (k : ℕ) : QRoutine (V × E) Bool (ListConf V s) :=
  if h : k < s then
    ((su_tR E R).kronLift (su_split E s)).comp
      (QRoutine.ofUnitary (su_swap ⟨k, h⟩) (su_swap_mem _))
  else QRoutine.identity

/-- A stage costs at most the preparation's queries. -/
private lemma su_stage_len_le (s : ℕ) (R : QRoutine V Bool (Option V)) (k : ℕ) :
    (su_stage E s R k).len ≤ R.len := by
  unfold su_stage
  split_ifs
  · simp [su_tR]
  · simp

/-- **One stage is within the preparation's error** of the next ideal state, with the
preparation's phase. -/
private lemma su_stage_close (R : QRoutine V Bool (Option V)) (x : V → Bool) {u : V → ℂ}
    (hu : IsQState (labelVec u)) {c : ℂ} {ε : ℝ}
    (hR : qNorm (R.run x *ᵥ qBasis blankLabel - c • labelVec u) ≤ ε) {s k : ℕ} (hk : k < s) :
    qNorm ((su_stage E s R k).run (fun p => x p.1) *ᵥ su_ideal E u s k
      - c • su_ideal E u s (k + 1)) ≤ ε := by
  have hst : su_stage E s R k = ((su_tR E R).kronLift (su_split E s)).comp
      (QRoutine.ofUnitary (su_swap ⟨k, hk⟩) (su_swap_mem _)) := by
    simp [su_stage, hk]
  rw [hst, QRoutine.comp_run, QRoutine.ofUnitary_run, ← Matrix.mulVec_mulVec,
    ← su_swap_split u hk, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, qNorm_mulVec (su_swap_mem _),
    su_ideal, QRoutine.run_close_kronLift (su_split_compat s), su_blank_eq, su_tR_run,
    su_tVec_sub_smul]
  have hξ : qNorm (su_env u s k) = 1 := by
    rw [qNorm, su_qNormSq_env u hu (by omega) k hk.le, Real.sqrt_one]
  rw [hξ, mul_one, qNorm, su_qNormSq_tVec]
  exact hR

end Config

/-- The setup routine over `V × E` for any finite pointed `E`: a uniform position
and `s` preparations at precision `η/s`, within `η` of `c₀ √π` on every input with
`r ≤ 2r̂ ≤ 4r` (`c₀ = c_setup^s`). -/
private theorem su_lw_setup (B : Finset V) {s rh : ℕ} (hs : 0 < s) (hr : 0 < rh)
    {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E] :
    ∃ (prepV : QRoutine (V × E) Bool (ListConf V s))
      (initV : QBasis (V × E) Bool (ListConf V s) → ℂ),
      IsQState initV ∧ prepV.len ≤ s * prepBudget B.card rh (η / s) ∧
      ∀ x : V → Bool, (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧
          ∀ Q : WalkChain (ListConf V s), Q.π = listπ B x →
            qNorm (prepV.run (fun p => x p.1) *ᵥ initV - c₀ • idealPrep Q) ≤ η := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hηs0 : 0 < η / s := div_pos hη0 hs'
  have hηs1 : η / s ≤ 1 :=
    (div_le_self hη0.le (by exact_mod_cast hs : (1 : ℝ) ≤ s)).trans hη1
  obtain ⟨R, hlen, -, hR⟩ := exists_coherentPrep_blank B hr hηs0 hηs1
  -- the uniform position, from a basis state by a free unitary
  have hb : IsQState (su_ideal E (0 : V → ℂ) s 0) := by
    rw [IsQState, su_ideal, qNormSq_splitVec, isQState_qBasis, one_mul, su_qNormSq_env_zero _ hs]
  set a₀ : QBasis (V × E) Bool (ListConf V s) := (none, none, (fun _ => none, ⟨0, hs⟩, none))
  have hab : qInner (qBasis a₀) (su_ideal E (0 : V → ℂ) s 0) = ((1 / Real.sqrt s : ℝ) : ℂ) := by
    rw [qInner_qBasis_left]
    simp [a₀, su_ideal, su_split, su_env_zero, su_blank]
  have ht : (0 : ℝ) ≤ 1 / Real.sqrt s := by positivity
  have hU := bisectRefl_mem_unitaryGroup (isQState_qBasis a₀) hb ht hab
  refine ⟨(QRoutine.ofUnitary _ hU).comp (su_chain (su_stage E s R) s), qBasis a₀,
    isQState_qBasis a₀, ?_, ?_⟩
  · rw [QRoutine.comp_len, QRoutine.ofUnitary_len, zero_add]
    exact (su_chain_len_le _ (su_stage_len_le s R) s).trans (Nat.mul_le_mul_left _ hlen)
  intro x h1 h2
  obtain ⟨c, hc, hcR⟩ := hR x h1 h2
  have hM : 0 < (markedIn B x).card := by omega
  refine ⟨c ^ s, by rw [norm_pow, hc, one_pow], fun Q hQ => ?_⟩
  have hinit : su_ideal E (0 : V → ℂ) s 0 = su_ideal E (markedLabelState B x) s 0 := by
    simp only [su_ideal, su_env_zero]
  rw [QRoutine.comp_run, QRoutine.ofUnitary_run, ← Matrix.mulVec_mulVec,
    bisectRefl_mulVec (isQState_qBasis a₀) ht hab, hinit,
    ← su_ideal_final (E := E) B x hs hM Q hQ]
  have h := su_chain_close (su_stage E s R) (fun p => x p.1)
    (fun n => su_ideal E (markedLabelState B x) s n) hc
    (fun k hk => su_stage_close R x (su_isQState_labelVec B x hM) hcR hk) s le_rfl
  calc _ ≤ (s : ℝ) * (η / s) := h
    _ = η := by field_simp


/-! # Proof of `lw_check` (prefix `ck_`)

`E = Fin (n + 1) × Bool × Option V` with `n = ⌈√|A|⌉ − 1`: a clock, a dilution bit and a partner
slot inside the query index. Every step of the routine is **controlled on the configuration**
(`ck_blk K`, the block-diagonal operator with block `K u` on the query registers of
configuration `u`), so the run is `ck_blk (fun u => ck_Kop …)` (`ck_markR_run`). For the
configuration `u` the candidates are `ck_C` (labels of `A` with a partner) with partner `ck_pt`.

* `ck_gad`: the AND gadget (query, remap-and-move `ck_Kmat`, query, phase, back; four queries)
  is exactly the diagonal phase on `ck_mk` (`ck_gad_eq`), which on the loaded state
  `(a, m, d, blank slot)` with blank answer is "`a` a good candidate and the condition on the
  clock `m` and bit `d`" (`ck_mk_beta`); non-candidates are never flagged.
* `ck_U0`: the preparation `ck_Prepmat` of the uniform state over clock values, candidates and
  bits, then `n` iterations (`ck_Imat N`: phase `−1` on good candidates with bit set and clock
  `> N`, diffusion `ck_Dmat N` on the clock values `> N`). Clock value `m` receives exactly `m`
  Grover iterations (`ck_iters_f`), and the diluted good mass is `≥ 1/4` (`ck_good_mass`, via
  `quarter_le_sum_sin_sq`).
* `ck_lev`: Grover's π/3 recursion (`ck_lev_mulVec`, failure `ε ↦ ε³`), and `ck_final`:
  `U† S U e = −e + 2U†(μb)`. Hence `ck_core`: on the blank query registers the block is exactly
  the identity if no candidate is good, and within `2 (3/4)^{3^M/2} ≤ η` of `−1` otherwise.
* `ck_blk_close`: the superposition argument; the errors of different configurations live in
  different blocks, so `‖(markV − flip) φ‖² = Σ_u |φ_u|² ‖e_u‖² ≤ η² ‖φ‖²`.
-/

/-! ## Generic helpers (adapted from the library's `CoherentPrep.lean`) -/

section CkGeneric

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The phase `φ` on the range of `P`: `1 − (1 − φ) P`. -/
private noncomputable def ck_phase (φ : ℂ) (P : Matrix H H ℂ) : Matrix H H ℂ :=
  1 - (1 - φ) • P

/-- The phase on the range of `P`, on vectors. -/
private lemma ck_phase_mulVec (φ : ℂ) (P : Matrix H H ℂ) (v : H → ℂ) :
    ck_phase φ P *ᵥ v = v - (1 - φ) • (P *ᵥ v) := by
  rw [ck_phase, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- A phase of modulus one on the range of a projector is unitary. -/
private lemma ck_phase_mem_unitaryGroup {φ : ℂ} (hφ : star φ * φ = 1) {P : Matrix H H ℂ}
    (hP : IsQProjector P) : ck_phase φ P ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ck_phase,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hP.1]
  have h2 : (1 - φ) * star (1 - φ) = star (1 - φ) + (1 - φ) := by
    rw [star_sub, star_one]
    linear_combination hφ
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hP.2]
  rw [smul_sub, smul_smul, h2, add_smul]
  abel

/-- A diagonal flag projector is a projector. -/
private lemma ck_isQProjector_flagProj (c : H → Bool) : IsQProjector (flagProj c) :=
  ⟨flagProj_conjTranspose c, flagProj_mul_self c⟩

/-- `−1` has modulus one. -/
private lemma ck_neg_one_star : star (-1 : ℂ) * (-1) = 1 := by norm_num

/-- **Grover's π/3 step** [Gro05]: if `U e = g + b` with `g` in the range of the projector `P`
and `b` in its kernel, then `U S₀ U† S_t U e = (ωε − 1 + ω) g + ωε b` with `ε = ‖b‖²`. -/
private lemma ck_pi3_step {U P : Matrix H H ℂ} (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hP : IsQProjector P) {e g b : H → ℂ} (he : IsQState e) (hψ : U *ᵥ e = g + b)
    (hg : P *ᵥ g = g) (hb : P *ᵥ b = 0) {ω : ℂ} (hω : (1 - ω) ^ 2 = -ω) :
    (U * (ck_phase ω (ketbra e) * (Uᴴ * (ck_phase ω P * U)))) *ᵥ e
      = (ω * (qNormSq b : ℂ) - 1 + ω) • g + (ω * (qNormSq b : ℂ)) • b := by
  have hUU : Uᴴ * U = 1 := conjTranspose_mul_self_of_unitary hU
  have hUU' : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have horth : qInner g b = 0 := by
    rw [← hg, qInner_mulVec_left, hP.1, hb, qInner_zero_right]
  have hnorm : qNormSq g + qNormSq b = 1 := by
    have h1 := qNormSq_add g b
    rw [← hψ, qNormSq_mulVec hU, he, horth, Complex.zero_re, mul_zero, add_zero] at h1
    linarith
  have hgg : qInner (g + b) g = (qNormSq g : ℂ) := by
    rw [qInner_add_left, qInner_self, ← qInner_conj g b, horth, star_zero, add_zero]
  have hee : qInner e e = 1 := by
    rw [qInner_self, he]
    simp
  have hin : qInner e (Uᴴ *ᵥ g) = (qNormSq g : ℂ) := by
    rw [← qInner_mulVec_left, hψ, hgg]
  have h1 : ck_phase ω P *ᵥ (U *ᵥ e) = (g + b) - (1 - ω) • g := by
    rw [ck_phase_mulVec, hψ, Matrix.mulVec_add, hg, hb, add_zero]
  have h2 : Uᴴ *ᵥ ((g + b) - (1 - ω) • g) = e - (1 - ω) • (Uᴴ *ᵥ g) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← hψ, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec]
  have h3 : ck_phase ω (ketbra e) *ᵥ (e - (1 - ω) • (Uᴴ *ᵥ g))
      = (e - (1 - ω) • (Uᴴ *ᵥ g)) - ((1 - ω) * (1 - (1 - ω) * qNormSq g)) • e := by
    rw [ck_phase_mulVec, ketbra_mulVec, qInner_sub_right, qInner_smul_right, hee, hin,
      smul_smul]
  have h4 : U *ᵥ ((e - (1 - ω) • (Uᴴ *ᵥ g)) - ((1 - ω) * (1 - (1 - ω) * qNormSq g)) • e)
      = (g + b) - (1 - ω) • g - ((1 - ω) * (1 - (1 - ω) * qNormSq g)) • (g + b) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hψ,
      Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, h1, h2, h3, h4]
  have hgn : (qNormSq g : ℂ) = 1 - qNormSq b := by
    rw [show qNormSq g = 1 - qNormSq b by linarith]
    push_cast
    ring
  rw [hgn]
  match_scalars <;> linear_combination (1 - (qNormSq b : ℂ)) * hω

/-- `ω = e^{iπ/3}`. -/
private noncomputable def ck_omega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- `|ω| = 1`. -/
private lemma ck_omega_normSq : Complex.normSq ck_omega = 1 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [ck_omega, Complex.normSq_mk]
  linear_combination (1 / 4 : ℝ) * h3

/-- `ω̄ ω = 1`. -/
private lemma ck_omega_star : star ck_omega * ck_omega = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ck_omega_normSq, Complex.ofReal_one]

/-- `(1 − ω)² = −ω`, the identity behind the cubing of the failure. -/
private lemma ck_omega_sq : (1 - ck_omega) ^ 2 = -ck_omega := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · simp [ck_omega, sq]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [ck_omega, sq]
    ring

end CkGeneric

/-! ## Operators controlled on the workspace -/

section CkBlock

variable {ι σ W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype W] [DecidableEq W]

/-- Split a basis state into its query registers and its workspace. -/
private def ck_eqv : QBasis ι σ W ≃ (Option ι × Option σ) × W where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, q.1.2, q.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- **A workspace-controlled operator**: `K w` on the query registers when the workspace is
`w`; the workspace is never changed. -/
private noncomputable def ck_blk (K : W → Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ) :
    Matrix (QBasis ι σ W) (QBasis ι σ W) ℂ :=
  (Matrix.blockDiagonal K).submatrix ck_eqv ck_eqv

/-- Controlled operators multiply blockwise. -/
private lemma ck_blk_mul (K K' : W → Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ) :
    ck_blk K * ck_blk K' = ck_blk (fun w => K w * K' w) := by
  rw [ck_blk, ck_blk, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  rfl

/-- The adjoint of a controlled operator is blockwise. -/
private lemma ck_blk_conjTranspose (K : W → Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ) :
    (ck_blk K)ᴴ = ck_blk (fun w => (K w)ᴴ) := by
  rw [ck_blk, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]
  rfl

/-- The controlled identity is the identity. -/
private lemma ck_blk_one :
    ck_blk (fun _ : W => (1 : Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ)) = 1 := by
  rw [ck_blk]
  exact (congrArg (fun M => Matrix.submatrix M ck_eqv ck_eqv) Matrix.blockDiagonal_one).trans
    (Matrix.submatrix_one_equiv ck_eqv)

/-- A controlled family of unitaries is unitary. -/
private lemma ck_blk_mem {K : W → Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ}
    (hK : ∀ w, K w ∈ Matrix.unitaryGroup (Option ι × Option σ) ℂ) :
    ck_blk K ∈ Matrix.unitaryGroup (QBasis ι σ W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ck_blk_conjTranspose,
    ck_blk_mul]
  have : (fun w => (K w)ᴴ * K w) = fun _ => 1 :=
    funext fun w => conjTranspose_mul_self_of_unitary (hK w)
  rw [this, ck_blk_one]

/-- A controlled operator on vectors. -/
private lemma ck_blk_mulVec_apply (K : W → Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ)
    (ψ : QBasis ι σ W → ℂ) (i : Option ι) (t : Option σ) (w : W) :
    (ck_blk K *ᵥ ψ) (i, t, w) = (K w *ᵥ fun q => ψ (q.1, q.2, w)) (i, t) := by
  simp only [Matrix.mulVec, dotProduct, ck_blk, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply]
  rw [← (ck_eqv (ι := ι) (σ := σ) (W := W)).symm.sum_comp, Fintype.sum_prod_type]
  simp [ck_eqv]

/-- Sums over the basis, regrouped by the workspace value. -/
private lemma ck_sum_split (f : QBasis ι σ W → ℝ) :
    ∑ p, f p = ∑ w, ∑ q : Option ι × Option σ, f (q.1, q.2, w) := by
  rw [← (ck_eqv (ι := ι) (σ := σ) (W := W)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- **Configuration-controlled closeness on every query-blank vector.** If on the blank query
registers of every workspace value `w` the block `K w` is within `ε` of `∓1` (`−1` exactly when
`c w`), then the controlled operator is within `ε‖φ‖` of the phase flip of `c` on every vector
`φ` with blank query registers: the errors of different workspace values are orthogonal. -/
private lemma ck_blk_close (K : W → Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ)
    (c : W → Prop) [DecidablePred c] {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ w, qNorm (K w *ᵥ qBasis (none, none)
      - (if c w then -qBasis (none, none) else qBasis (none, none))) ≤ ε)
    (φ : QBasis ι σ W → ℂ) (hφ : SuppIn {p | p.1 = none ∧ p.2.1 = none} φ) :
    qNorm (ck_blk K *ᵥ φ - phaseFlip (fun p : QBasis ι σ W => p.2.2) c φ) ≤ ε * qNorm φ := by
  set e : Option ι × Option σ → ℂ := qBasis (none, none) with he
  set δ : W → Option ι × Option σ → ℂ := fun w => K w *ᵥ e - (if c w then -e else e) with hδ
  have hφq : ∀ (q : Option ι × Option σ) w, φ (q.1, q.2, w) = φ (none, none, w) * e q := by
    intro q w
    by_cases h : q = (none, none)
    · subst h
      simp [e]
    · have h0 : φ (q.1, q.2, w) = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := hφ _ hne
        exact h (Prod.ext h1 h2)
      simp [e, h, h0]
  have hD : ∀ (q : Option ι × Option σ) w,
      (ck_blk K *ᵥ φ - phaseFlip (fun p : QBasis ι σ W => p.2.2) c φ) (q.1, q.2, w)
        = φ (none, none, w) * δ w q := by
    intro q w
    have h1 : (fun q' : Option ι × Option σ => φ (q'.1, q'.2, w)) = φ (none, none, w) • e := by
      funext q'
      rw [hφq, Pi.smul_apply, smul_eq_mul]
    rw [Pi.sub_apply, ck_blk_mulVec_apply, h1, Matrix.mulVec_smul, phaseFlip, Pi.sub_apply,
      badPart_apply, goodPart_apply, hφq]
    simp only [hδ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases hc : c w <;> simp only [hc, ↓reduceIte, Pi.neg_apply] <;> ring
  have hδle : ∀ w, qNormSq (δ w) ≤ ε ^ 2 := by
    intro w
    rw [← qNorm_sq]
    exact pow_le_pow_left₀ (qNorm_nonneg _) (hK w) 2
  have hsq : qNormSq (ck_blk K *ᵥ φ - phaseFlip (fun p : QBasis ι σ W => p.2.2) c φ)
      ≤ (ε * qNorm φ) ^ 2 := by
    rw [mul_pow, qNorm_sq, qNormSq_def, qNormSq_def, ck_sum_split, ck_sum_split]
    simp only [hD, hφq, Complex.normSq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ q : Option ι × Option σ, Complex.normSq (δ w q) = qNormSq (δ w) := rfl
    have h2 : ∑ q : Option ι × Option σ, Complex.normSq (e q) = 1 := qNormSq_qBasis _
    rw [h1, h2, mul_one]
    have := Complex.normSq_nonneg (φ (none, none, w))
    nlinarith [hδle w]
  exact qNorm_le_of_qNormSq_le (mul_nonneg hε (qNorm_nonneg φ)) hsq

end CkBlock


/-! ## The query registers of the check -/

section CkOracle

variable {ι σ W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype W] [DecidableEq W]

/-- The oracle on the query registers alone. -/
private def ck_omap (a : ι → σ) : Option ι × Option σ → Option ι × Option σ
  | (none, t) => (none, t)
  | (some i, t) => (some i, Equiv.swap none (some (a i)) t)

/-- The oracle on the query registers is an involution. -/
private lemma ck_omap_involutive (a : ι → σ) : Function.Involutive (ck_omap a) := by
  rintro ⟨_ | i, t⟩ <;> simp [ck_omap]

/-- The oracle unitary on the query registers. -/
private noncomputable def ck_Omat (a : ι → σ) :
    Matrix (Option ι × Option σ) (Option ι × Option σ) ℂ :=
  qPerm (Function.Involutive.toPerm _ (ck_omap_involutive a))

/-- The oracle on the query registers, on vectors. -/
private lemma ck_Omat_mulVec_apply (a : ι → σ) (ψ : Option ι × Option σ → ℂ)
    (q : Option ι × Option σ) : (ck_Omat a *ᵥ ψ) q = ψ (ck_omap a q) := by
  rw [ck_Omat, qPerm_mulVec_apply]
  rfl

/-- **The oracle is controlled on nothing**: it acts on the query registers alone. -/
private lemma ck_oracleMat_eq (a : ι → σ) :
    (oracleMat a : Matrix (QBasis ι σ W) (QBasis ι σ W) ℂ) = ck_blk (fun _ => ck_Omat a) := by
  refine matrix_ext_of_mulVec_qBasis fun r => ?_
  funext p
  obtain ⟨i, t, w⟩ := p
  rw [ck_blk_mulVec_apply, ck_Omat_mulVec_apply, oracleMat_mulVec_apply]
  rcases i with _ | i <;> rfl

end CkOracle

/-- The extra label component: a clock, a dilution bit and a partner slot. -/
private abbrev ck_E (V : Type) (n : ℕ) : Type := Fin (n + 1) × Bool × Option V

/-- The query registers of the check: index `Option (V × E)` and answer `Option Bool`. -/
private abbrev ck_X (V : Type) (n : ℕ) : Type := Option (V × ck_E V n) × Option Bool

section CkX

variable {n : ℕ}

/-- **The move**: a candidate label `v` with blank slot goes to its partner `pt v`, keeping `v` in
the partner slot; the inverse move; every other index is fixed. -/
private def ck_mv (C : Finset V) (pt : V → V) : Option (V × ck_E V n) → Option (V × ck_E V n)
  | none => none
  | some (v, m, d, none) => if v ∈ C then some (pt v, m, d, some v) else some (v, m, d, none)
  | some (w, m, d, some a) =>
      if a ∈ C ∧ pt a = w then some (a, m, d, none) else some (w, m, d, some a)

/-- The move is an involution. -/
private lemma ck_mv_involutive (C : Finset V) (pt : V → V) :
    Function.Involutive (ck_mv (n := n) C pt) := by
  rintro (_ | ⟨v, m, d, _ | a⟩)
  · rfl
  · by_cases hv : v ∈ C <;> simp [ck_mv, hv]
  · by_cases ha : a ∈ C ∧ pt a = v
    · obtain ⟨ha, rfl⟩ := ha
      simp [ck_mv, ha]
    · simp [ck_mv, ha]

/-- **The remap and move**: move the index and, if it moved, swap the answer `none ↔ some true`. -/
private def ck_kmap (C : Finset V) (pt : V → V) : ck_X V n → ck_X V n := fun p =>
  (ck_mv C pt p.1, if ck_mv C pt p.1 = p.1 then p.2 else Equiv.swap none (some true) p.2)

/-- The remap and move is an involution. -/
private lemma ck_kmap_involutive (C : Finset V) (pt : V → V) :
    Function.Involutive (ck_kmap (n := n) C pt) := by
  rintro ⟨i, t⟩
  have hi := ck_mv_involutive (n := n) C pt i
  by_cases h : ck_mv C pt i = i
  · simp [ck_kmap, h]
  · have h' : ¬ i = ck_mv C pt i := fun h2 => h h2.symm
    simp [ck_kmap, hi, h, h']

/-- The remap and move as a unitary. -/
private noncomputable def ck_Kmat (C : Finset V) (pt : V → V) :
    Matrix (ck_X V n) (ck_X V n) ℂ :=
  qPerm (Function.Involutive.toPerm _ (ck_kmap_involutive C pt))

/-- The remap and move, on vectors. -/
private lemma ck_Kmat_mulVec_apply (C : Finset V) (pt : V → V) (ψ : ck_X V n → ℂ)
    (q : ck_X V n) : (ck_Kmat C pt *ᵥ ψ) q = ψ (ck_kmap C pt q) := by
  rw [ck_Kmat, qPerm_mulVec_apply]
  rfl

/-- A condition on the clock and the dilution bit, read from the index. -/
private def ck_cond (cond : Fin (n + 1) → Bool → Bool) : Option (V × ck_E V n) → Bool
  | none => false
  | some (_, m, d, _) => cond m d

/-- The phase `φ` on the answer `some true`, under a condition on the index. -/
private noncomputable def ck_Phmat (φ : ℂ) (cond : Fin (n + 1) → Bool → Bool) :
    Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_phase φ (flagProj fun p => decide (p.2 = some true) && ck_cond cond p.1)

/-- The composite permutation of the gadget before its phase. -/
private def ck_pi (x : V → Bool) (C : Finset V) (pt : V → V) (p : ck_X V n) : ck_X V n :=
  ck_omap (fun q : V × ck_E V n => x q.1)
    (ck_kmap C pt (ck_omap (fun q : V × ck_E V n => x q.1) p))

/-- The flag phased by the gadget. -/
private def ck_mk (x : V → Bool) (C : Finset V) (pt : V → V) (cond : Fin (n + 1) → Bool → Bool)
    (p : ck_X V n) : Bool :=
  decide ((ck_pi x C pt p).2 = some true) && ck_cond cond (ck_pi x C pt p).1

/-- **The AND gadget** (four queries): query, remap and move, query, phase, and back. -/
private noncomputable def ck_gad (x : V → Bool) (C : Finset V) (pt : V → V) (φ : ℂ)
    (cond : Fin (n + 1) → Bool → Bool) : Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_Omat (fun q : V × ck_E V n => x q.1) * (ck_Kmat C pt * (ck_Omat (fun q : V × ck_E V n => x q.1)
    * (ck_Phmat φ cond * (ck_Omat (fun q : V × ck_E V n => x q.1)
    * (ck_Kmat C pt * ck_Omat (fun q : V × ck_E V n => x q.1))))))

/-- **The gadget is a diagonal phase** on its flag. -/
private lemma ck_gad_eq (x : V → Bool) (C : Finset V) (pt : V → V) (φ : ℂ)
    (cond : Fin (n + 1) → Bool → Bool) :
    ck_gad x C pt φ cond = ck_phase φ (flagProj (ck_mk x C pt cond)) := by
  refine matrix_ext_of_mulVec_qBasis fun r => ?_
  funext p
  simp only [ck_gad, ck_Phmat, ← Matrix.mulVec_mulVec, ck_Omat_mulVec_apply,
    ck_Kmat_mulVec_apply, ck_phase_mulVec, Pi.sub_apply, Pi.smul_apply, flagProj_mulVec,
    goodPart_apply, ck_omap_involutive _ _, ck_kmap_involutive _ _ _]
  rfl

/-- The flag of the gadget on a loaded basis state: a good candidate under the condition. -/
private lemma ck_mk_beta (x : V → Bool) (C : Finset V) (pt : V → V)
    (cond : Fin (n + 1) → Bool → Bool) (a : V) (m : Fin (n + 1)) (d : Bool) :
    ck_mk x C pt cond (some (a, m, d, none), none)
      = (decide (a ∈ C ∧ x a = true ∧ x (pt a) = true) && cond m d) := by
  by_cases ha : a ∈ C
  · cases hxa : x a <;> cases hxb : x (pt a) <;>
      simp [ck_mk, ck_pi, ck_omap, ck_kmap, ck_mv, ck_cond, ha, hxa, hxb, Equiv.swap_apply_def]
  · simp [ck_mk, ck_pi, ck_omap, ck_kmap, ck_mv, ck_cond, ha]

/-- The flag of the gadget on the blank query registers. -/
private lemma ck_mk_blank (x : V → Bool) (C : Finset V) (pt : V → V)
    (cond : Fin (n + 1) → Bool → Bool) : ck_mk x C pt cond ((none, none) : ck_X V n) = false := by
  simp [ck_mk, ck_pi, ck_omap, ck_kmap, ck_mv]

end CkX

/-! ## Loaded states -/

section CkVec

variable {n : ℕ}

/-- The blank query registers. -/
private def ck_e : ck_X V n → ℂ := qBasis (none, none)

/-- **A loaded state**: amplitude `f a m d` on the index `(a, m, d, blank slot)` with a blank
answer, zero elsewhere. -/
private def ck_vec (f : V → Fin (n + 1) → Bool → ℂ) : ck_X V n → ℂ
  | (some (a, m, d, none), none) => f a m d
  | _ => 0

/-- Loaded states as a linear map. -/
private def ck_vecL : (V → Fin (n + 1) → Bool → ℂ) →ₗ[ℂ] (ck_X V n → ℂ) where
  toFun := ck_vec
  map_add' f g := by
    funext p
    rcases p with ⟨_ | ⟨a, m, d, _ | v⟩, _ | t⟩ <;> simp [ck_vec]
  map_smul' c f := by
    funext p
    rcases p with ⟨_ | ⟨a, m, d, _ | v⟩, _ | t⟩ <;> simp [ck_vec]

/-- The linear map is `ck_vec`. -/
private lemma ck_vecL_apply (f : V → Fin (n + 1) → Bool → ℂ) : ck_vecL f = ck_vec f := rfl

/-- The squared norm of a loaded state. -/
private lemma ck_qNormSq_vec (f : V → Fin (n + 1) → Bool → ℂ) :
    qNormSq (ck_vec f) = ∑ a, ∑ m, ∑ d, Complex.normSq (f a m d) := by
  rw [qNormSq_def]
  simp [ck_vec, Fintype.sum_prod_type, Fintype.sum_option]

/-- The inner product of loaded states. -/
private lemma ck_qInner_vec (f g : V → Fin (n + 1) → Bool → ℂ) :
    qInner (ck_vec f) (ck_vec g) = ∑ a, ∑ m, ∑ d, star (f a m d) * g a m d := by
  rw [qInner_def]
  simp [ck_vec, Fintype.sum_prod_type, Fintype.sum_option]

/-- The blank registers are orthogonal to every loaded state. -/
private lemma ck_qInner_e_vec (f : V → Fin (n + 1) → Bool → ℂ) :
    qInner (ck_e (V := V) (n := n)) (ck_vec f) = 0 := by
  rw [qInner_def]
  simp [ck_e, qBasis_apply, ck_vec]

/-- The blank registers form a unit vector. -/
private lemma ck_isQState_e : IsQState (ck_e (V := V) (n := n)) := isQState_qBasis _

/-- The good part of a loaded state for a flag. -/
private lemma ck_goodPart_vec (c : ck_X V n → Bool) (f : V → Fin (n + 1) → Bool → ℂ) :
    goodPart c (· = true) (ck_vec f)
      = ck_vec (fun a m d => if c (some (a, m, d, none), none) = true then f a m d else 0) := by
  funext p
  rw [goodPart_apply]
  rcases p with ⟨_ | ⟨a, m, d, _ | v⟩, _ | t⟩ <;> simp [ck_vec]

/-- A flag phase on a loaded state. -/
private lemma ck_phase_vec (φ : ℂ) (c : ck_X V n → Bool) (f : V → Fin (n + 1) → Bool → ℂ) :
    ck_phase φ (flagProj c) *ᵥ ck_vec f
      = ck_vec (fun a m d => if c (some (a, m, d, none), none) = true then φ * f a m d
          else f a m d) := by
  rw [ck_phase_mulVec, flagProj_mulVec, ck_goodPart_vec, ← ck_vecL_apply, ← ck_vecL_apply,
    ← ck_vecL_apply, ← map_smul, ← map_sub]
  congr 1
  funext a m d
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- A flag phase fixes the blank registers if they are not flagged. -/
private lemma ck_phase_e (φ : ℂ) {c : ck_X V n → Bool} (hc : c (none, none) = false) :
    ck_phase φ (flagProj c) *ᵥ ck_e = ck_e := by
  rw [ck_phase_mulVec, flagProj_mulVec]
  have : goodPart c (· = true) (ck_e (V := V) (n := n)) = 0 := by
    funext p
    rw [goodPart_apply]
    by_cases hp : p = (none, none)
    · subst hp
      simp [hc]
    · simp [ck_e, hp]
  rw [this, smul_zero, sub_zero]

/-- **The gadget on a loaded state**: the phase `φ` on the good candidates under the
condition. -/
private lemma ck_gad_vec (x : V → Bool) (C : Finset V) (pt : V → V) (φ : ℂ)
    (cond : Fin (n + 1) → Bool → Bool) (f : V → Fin (n + 1) → Bool → ℂ) :
    ck_gad x C pt φ cond *ᵥ ck_vec f
      = ck_vec (fun a m d => if (decide (a ∈ C ∧ x a = true ∧ x (pt a) = true) && cond m d)
          = true then φ * f a m d else f a m d) := by
  rw [ck_gad_eq, ck_phase_vec]
  simp only [ck_mk_beta]

/-- The gadget fixes the blank registers. -/
private lemma ck_gad_e (x : V → Bool) (C : Finset V) (pt : V → V) (φ : ℂ)
    (cond : Fin (n + 1) → Bool → Bool) : ck_gad x C pt φ cond *ᵥ ck_e = ck_e := by
  rw [ck_gad_eq]
  exact ck_phase_e φ (ck_mk_blank x C pt cond)

end CkVec

/-! ## The clock-randomized base -/

section CkBase

variable {n : ℕ}

/-- The amplitude of the search state at one clock value: `1/√(2|C|)`. -/
private noncomputable def ck_cs (C : Finset V) : ℝ := 1 / Real.sqrt (2 * C.card)

/-- `cs² · 2|C| = 1` for a nonempty candidate set. -/
private lemma ck_cs_sq {C : Finset V} (hC : C.Nonempty) :
    ck_cs C * ck_cs C * (2 * C.card) = 1 := by
  have h : (0 : ℝ) < 2 * C.card := by have := hC.card_pos; positivity
  rw [ck_cs, div_mul_div_comm, one_mul, Real.mul_self_sqrt h.le, div_mul_cancel₀ _ h.ne']

/-- **The search state at clock value `m`**: uniform over candidates and dilution bits. -/
private noncomputable def ck_s (C : Finset V) (m : Fin (n + 1)) : ck_X V n → ℂ :=
  ck_vec fun a m' _ => if m' = m ∧ a ∈ C then (ck_cs C : ℂ) else 0

/-- The search state is a unit vector. -/
private lemma ck_isQState_s {C : Finset V} (hC : C.Nonempty) (m : Fin (n + 1)) :
    IsQState (ck_s (V := V) C m) := by
  rw [IsQState, ck_s, ck_qNormSq_vec]
  simp only [apply_ite Complex.normSq, Complex.normSq_ofReal, Complex.normSq_zero]
  have h : ∀ a : V, (∑ m' : Fin (n + 1), ∑ _d : Bool,
      if m' = m ∧ a ∈ C then ck_cs C * ck_cs C else 0)
        = if a ∈ C then 2 * (ck_cs C * ck_cs C) else 0 := by
    intro a
    by_cases ha : a ∈ C
    · simp [ha, Finset.sum_ite_eq']
    · simp [ha]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  linear_combination ck_cs_sq hC

/-- Without candidates the search state vanishes. -/
private lemma ck_s_empty {C : Finset V} (hC : C = ∅) (m : Fin (n + 1)) :
    ck_s (V := V) C m = 0 := by
  subst hC
  funext p
  rcases p with ⟨_ | ⟨a, m', d, _ | v⟩, _ | t⟩ <;> simp [ck_s, ck_vec]

/-- Search states at different clock values are orthogonal. -/
private lemma ck_qInner_s_s (C : Finset V) {m m' : Fin (n + 1)} (h : m ≠ m') :
    qInner (ck_s (V := V) C m) (ck_s C m') = 0 := by
  rw [ck_s, ck_s, ck_qInner_vec]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = m
  · subst hk
    simp [h]
  · simp [hk]

/-- The inner product of a search state with a loaded state. -/
private lemma ck_qInner_s_vec (C : Finset V) (m : Fin (n + 1)) (f : V → Fin (n + 1) → Bool → ℂ) :
    qInner (ck_s C m) (ck_vec f) = (ck_cs C : ℂ) * ∑ a ∈ C, ∑ d, f a m d := by
  rw [ck_s, ck_qInner_vec, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
  have h1 : ∑ a ∈ Finset.univ.filter (· ∈ C), ∑ k : Fin (n + 1), ∑ d : Bool,
      star (if k = m ∧ a ∈ C then (ck_cs C : ℂ) else 0) * f a k d
        = ∑ a ∈ C, (ck_cs C : ℂ) * ∑ d, f a m d := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single m]
    · simp [ha]
      ring
    · intro k _ hk
      simp [hk]
    · simp
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ C), ∑ k : Fin (n + 1), ∑ d : Bool,
      star (if k = m ∧ a ∈ C then (ck_cs C : ℂ) else 0) * f a k d = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' : a ∉ C := (Finset.mem_filter.mp ha).2
    simp [ha']
  rw [h1, h2, add_zero]

/-- The blank registers are orthogonal to the search states. -/
private lemma ck_qInner_s_e (C : Finset V) (m : Fin (n + 1)) :
    qInner (ck_s C m) (ck_e (V := V) (n := n)) = 0 := by
  rw [← qInner_conj, ck_s, ck_qInner_e_vec, star_zero]

/-- The sum of the clock-sector projectors is a projector. -/
private lemma ck_isQProjector_sum (C : Finset V) (T : Finset (Fin (n + 1))) :
    IsQProjector (∑ m ∈ T, ketbra (ck_s (V := V) C m)) := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · simp only [ck_s_empty hC]
    have h0 : ketbra (0 : ck_X V n → ℂ) = 0 := by
      ext i j
      simp [ketbra, Matrix.vecMulVec_apply]
    simp only [h0, Finset.sum_const_zero]
    exact ⟨Matrix.conjTranspose_zero, by rw [Matrix.zero_mul]⟩
  constructor
  · rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun m _ => (isQProjector_ketbra (ck_isQState_s hC m)).1
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · exact (isQProjector_ketbra (ck_isQState_s hC m)).2
    · intro k _ hk
      rw [ketbra, ketbra, Matrix.vecMulVec_mul_vecMulVec]
      have : star (ck_s (V := V) C m) ⬝ᵥ ck_s C k = 0 := ck_qInner_s_s C (Ne.symm hk)
      rw [this, zero_smul]
      ext i j
      simp [Matrix.vecMulVec_apply]
    · intro h
      exact absurd hm h

/-- **The clock-controlled diffusion** of the `N`-th iteration: the reflection `1 − 2|s_m⟩⟨s_m|`
for every clock value `m > N`. -/
private noncomputable def ck_Dmat (C : Finset V) (N : ℕ) : Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_phase (-1) (∑ m ∈ univ.filter (fun m : Fin (n + 1) => N < (m : ℕ)), ketbra (ck_s C m))

/-- The diffusion is unitary. -/
private lemma ck_Dmat_mem (C : Finset V) (N : ℕ) :
    ck_Dmat (V := V) (n := n) C N ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  ck_phase_mem_unitaryGroup ck_neg_one_star (ck_isQProjector_sum C _)

/-- The diffusion on vectors. -/
private lemma ck_Dmat_mulVec (C : Finset V) (N : ℕ) (v : ck_X V n → ℂ) :
    ck_Dmat C N *ᵥ v = v - (2 : ℂ) • ∑ m ∈ univ.filter (fun m : Fin (n + 1) => N < (m : ℕ)),
      qInner (ck_s C m) v • ck_s C m := by
  rw [ck_Dmat, ck_phase_mulVec, Matrix.sum_mulVec]
  simp only [ketbra_mulVec]
  norm_num

/-- The diffusion fixes the blank registers. -/
private lemma ck_Dmat_e (C : Finset V) (N : ℕ) :
    ck_Dmat (V := V) (n := n) C N *ᵥ ck_e = ck_e := by
  rw [ck_Dmat_mulVec]
  simp [ck_qInner_s_e]

/-- **The diffusion on a loaded state.** -/
private lemma ck_Dmat_vec (C : Finset V) (N : ℕ) (f : V → Fin (n + 1) → Bool → ℂ) :
    ck_Dmat C N *ᵥ ck_vec f = ck_vec (fun a m d => f a m d
      - if N < (m : ℕ) ∧ a ∈ C then 2 * ((ck_cs C : ℂ) * ck_cs C) * ∑ a' ∈ C, ∑ d', f a' m d'
        else 0) := by
  rw [ck_Dmat_mulVec]
  simp only [ck_qInner_s_vec]
  simp only [ck_s, ← ck_vecL_apply, ← map_smul, ← map_sum, ← map_sub]
  congr 1
  funext a m d
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  by_cases hN : N < (m : ℕ)
  · rw [Finset.sum_eq_single m]
    · by_cases ha : a ∈ C
      · simp [hN, ha]
        ring
      · simp [ha]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hm
      exact absurd (by simpa using hN) hm
  · rw [Finset.sum_eq_zero]
    · simp [hN]
    · intro k hk
      have hk' : N < (k : ℕ) := (Finset.mem_filter.mp hk).2
      have hmk : m ≠ k := fun h => hN (h ▸ hk')
      simp [hmk]

/-- The amplitude of the start state: `1/√((n+1)·2|C|)`. -/
private noncomputable def ck_c0 (n : ℕ) (C : Finset V) : ℝ :=
  1 / Real.sqrt ((n + 1) * (2 * C.card))

/-- `c₀² · (n+1)·2|C| = 1` for a nonempty candidate set. -/
private lemma ck_c0_sq {C : Finset V} (hC : C.Nonempty) :
    ck_c0 n C * ck_c0 n C * ((n + 1) * (2 * C.card)) = 1 := by
  have h : (0 : ℝ) < (n + 1) * (2 * C.card) := by have := hC.card_pos; positivity
  rw [ck_c0, div_mul_div_comm, one_mul, Real.mul_self_sqrt h.le, div_mul_cancel₀ _ h.ne']

/-- **The start state of the base**: uniform over clock values, candidates and dilution bits. -/
private noncomputable def ck_psi0 (C : Finset V) : ck_X V n → ℂ :=
  ck_vec fun a _ _ => if a ∈ C then (ck_c0 n C : ℂ) else 0

/-- The start state is a unit vector. -/
private lemma ck_isQState_psi0 {C : Finset V} (hC : C.Nonempty) :
    IsQState (ck_psi0 (V := V) (n := n) C) := by
  rw [IsQState, ck_psi0, ck_qNormSq_vec]
  simp only [apply_ite Complex.normSq, Complex.normSq_ofReal, Complex.normSq_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  linear_combination ck_c0_sq hC

/-- The reflection axis mapping the blank registers to the start state. -/
private noncomputable def ck_w (C : Finset V) : ck_X V n → ℂ :=
  if C.Nonempty then ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ck_e + ck_psi0 C) else ck_e

/-- `(1/√2)² = 1/2`. -/
private lemma ck_half :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- The reflection axis is a unit vector. -/
private lemma ck_isQState_w (C : Finset V) : IsQState (ck_w (V := V) (n := n) C) := by
  rw [ck_w]
  split_ifs with hC
  · rw [IsQState, qNormSq_smul, qNormSq_add, ck_isQState_e, ck_isQState_psi0 hC, ck_psi0,
      ck_qInner_e_vec, Complex.normSq_ofReal, Complex.zero_re, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · exact ck_isQState_e

/-- **The preparation**: the reflection about `ck_w`. -/
private noncomputable def ck_Prepmat (C : Finset V) : Matrix (ck_X V n) (ck_X V n) ℂ :=
  stateRefl (ck_w C)

/-- The preparation is unitary. -/
private lemma ck_Prepmat_mem (C : Finset V) :
    ck_Prepmat (V := V) (n := n) C ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  stateRefl_mem_unitaryGroup (ck_isQState_w C)

/-- The preparation maps the blank registers to the start state. -/
private lemma ck_Prepmat_e {C : Finset V} (hC : C.Nonempty) :
    ck_Prepmat (V := V) (n := n) C *ᵥ ck_e = ck_psi0 C := by
  rw [ck_Prepmat, ck_w]
  simp only [hC, ↓reduceIte]
  rw [stateRefl_mulVec, qInner_smul_left, qInner_add_left,
    qInner_self, ck_isQState_e, ← qInner_conj, ck_psi0, ck_qInner_e_vec, star_zero, add_zero,
    smul_smul]
  have hc : 2 * (star ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      = 1 := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one, mul_one, mul_assoc, ck_half]
    norm_num
  rw [hc, one_smul]
  abel

/-- Without candidates the preparation fixes the blank registers. -/
private lemma ck_Prepmat_e_empty {C : Finset V} (hC : C = ∅) :
    ck_Prepmat (V := V) (n := n) C *ᵥ ck_e = ck_e := by
  have hC' : ¬ C.Nonempty := by rw [hC]; exact Finset.not_nonempty_empty
  rw [ck_Prepmat, ck_w]
  simp only [hC', ↓reduceIte]
  rw [stateRefl_mulVec, qInner_self, ck_isQState_e]
  norm_num
  module

/-- The condition of the `N`-th base iteration: dilution bit set and clock above `N`. -/
private def ck_condI (N : ℕ) : Fin (n + 1) → Bool → Bool := fun m d => d && decide (N < (m : ℕ))

/-- The condition of the recursion and the final reflection: dilution bit set. -/
private def ck_condT : Fin (n + 1) → Bool → Bool := fun _ d => d

/-- **The `N`-th base iteration**: the phase `−1` on good candidates with clock above `N`, then
the diffusion of the clock values above `N`. -/
private noncomputable def ck_Imat (x : V → Bool) (C : Finset V) (pt : V → V) (N : ℕ) :
    Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_Dmat C N * ck_gad x C pt (-1) (ck_condI N)

/-- The first `N` base iterations. -/
private noncomputable def ck_iters (x : V → Bool) (C : Finset V) (pt : V → V) :
    ℕ → Matrix (ck_X V n) (ck_X V n) ℂ
  | 0 => 1
  | N + 1 => ck_Imat x C pt N * ck_iters x C pt N

/-- **The base** `U₀`: the preparation, then the `n` clock-controlled iterations. -/
private noncomputable def ck_U0 (x : V → Bool) (C : Finset V) (pt : V → V) :
    Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_iters x C pt n * ck_Prepmat C

/-- The good fraction of the diluted search: `|good candidates| / (2|C|)`. -/
private noncomputable def ck_p (x : V → Bool) (C : Finset V) (pt : V → V) : ℝ :=
  ((C.filter fun a => x a = true ∧ x (pt a) = true).card : ℝ) / (2 * C.card)

/-- The amplitudes after `N` base iterations. -/
private noncomputable def ck_f (x : V → Bool) (C : Finset V) (pt : V → V) (N : ℕ) :
    V → Fin (n + 1) → Bool → ℂ := fun a m d =>
  (ck_c0 n C : ℂ) * (-1) ^ min (m : ℕ) N *
    (if a ∈ C then
      (if (x a = true ∧ x (pt a) = true) ∧ d = true then
        ((ampA (ck_p x C pt) (min (m : ℕ) N) : ℝ) : ℂ)
        else ((ampB (ck_p x C pt) (min (m : ℕ) N) : ℝ) : ℂ))
      else 0)

/-- The phased amplitudes of the `N`-th iteration summed over a clock sector above `N`. -/
private lemma ck_sum_phased (C : Finset V) (x : V → Bool) (pt : V → V) (N : ℕ) (m : Fin (n + 1))
    (hN : N < (m : ℕ)) :
    ∑ a ∈ C, ∑ d, (if (decide (a ∈ C ∧ x a = true ∧ x (pt a) = true) && ck_condI N m d) = true
        then -1 * ck_f x C pt N a m d else ck_f x C pt N a m d)
      = (ck_c0 n C : ℂ) * (-1) ^ N *
        (-((C.filter fun a => x a = true ∧ x (pt a) = true).card : ℂ)
            * ((ampA (ck_p x C pt) N : ℝ) : ℂ)
          + (2 * (C.card : ℂ) - (C.filter fun a => x a = true ∧ x (pt a) = true).card)
            * ((ampB (ck_p x C pt) N : ℝ) : ℂ)) := by
  have hmin : min (m : ℕ) N = N := min_eq_right hN.le
  set A := ((ampA (ck_p x C pt) N : ℝ) : ℂ)
  set B := ((ampB (ck_p x C pt) N : ℝ) : ℂ)
  set c := (ck_c0 n C : ℂ)
  have h1 : ∀ a ∈ C, ∑ d, (if (decide (a ∈ C ∧ x a = true ∧ x (pt a) = true)
        && ck_condI N m d) = true then -1 * ck_f x C pt N a m d else ck_f x C pt N a m d)
      = (if x a = true ∧ x (pt a) = true then -(c * (-1) ^ N * A) else c * (-1) ^ N * B)
        + c * (-1) ^ N * B := by
    intro a ha
    rw [Fintype.sum_bool]
    by_cases hg : x a = true ∧ x (pt a) = true
    · simp [ck_condI, ck_f, ha, hg, hN, hmin, A, B, c]
    · simp [ck_condI, ck_f, ha, hg, hN, hmin, B, c]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := C) (fun a => x a = true ∧ x (pt a) = true)
  have hcardC : ((C.filter fun a => x a = true ∧ x (pt a) = true).card : ℂ)
      + ((C.filter fun a => ¬ (x a = true ∧ x (pt a) = true)).card : ℂ) = C.card := by
    exact_mod_cast hcard
  linear_combination (c * (-1) ^ N * B) * hcardC

/-- The normalization of the diffusion term: `2 cs² · (−g A + (2|C| − g) B) = −2pA + (2 − 2p)B`. -/
private lemma ck_K_alg (c σ A B cs g K p : ℂ) (hcs : cs * cs * (2 * K) = 1) (hp : g = 2 * K * p) :
    2 * (cs * cs) * (c * σ * (-g * A + (2 * K - g) * B))
      = c * σ * (-(2 * p) * A + (2 - 2 * p) * B) := by
  linear_combination (c * σ * 2 * (-p * A + (1 - p) * B)) * hcs
    + (-(c * σ * 2 * cs * cs * (A + B))) * hp

/-- **One base iteration** advances the amplitudes on every clock value above `N` by one Grover
step (with a sign) and leaves the others. -/
private lemma ck_Imat_f {C : Finset V} (hC : C.Nonempty) (x : V → Bool) (pt : V → V) (N : ℕ) :
    ck_Imat x C pt N *ᵥ ck_vec (ck_f x C pt N) = ck_vec (ck_f (n := n) x C pt (N + 1)) := by
  rw [ck_Imat, ← Matrix.mulVec_mulVec, ck_gad_vec, ck_Dmat_vec]
  congr 1
  funext a m d
  by_cases hN : N < (m : ℕ)
  · rw [ck_sum_phased C x pt N m hN]
    have hmin : min (m : ℕ) N = N := min_eq_right hN.le
    have hmin' : min (m : ℕ) (N + 1) = N + 1 := min_eq_right hN
    have hcs : ((ck_cs C : ℂ) * ck_cs C) * (2 * C.card) = 1 := by
      exact_mod_cast ck_cs_sq hC
    have hp : ((C.filter fun a => x a = true ∧ x (pt a) = true).card : ℂ)
        = 2 * C.card * (ck_p x C pt : ℂ) := by
      have h0 : (0 : ℝ) < 2 * C.card := by have := hC.card_pos; positivity
      have : ((C.filter fun a => x a = true ∧ x (pt a) = true).card : ℝ)
          = 2 * C.card * ck_p x C pt := by
        simp only [ck_p]
        field_simp
      exact_mod_cast this
    have hK := ck_K_alg (ck_c0 n C) ((-1) ^ N) (ampA (ck_p x C pt) N) (ampB (ck_p x C pt) N)
      (ck_cs C) _ _ _ hcs hp
    by_cases ha : a ∈ C
    · have hcond : (decide (a ∈ C ∧ x a = true ∧ x (pt a) = true) && ck_condI N m d)
          = decide ((x a = true ∧ x (pt a) = true) ∧ d = true) := by
        cases d <;> simp [ck_condI, ha, hN]
      rw [hcond]
      simp only [ck_f, ha, hmin, hmin', ↓reduceIte, decide_eq_true_eq, pow_succ, ampA_succ,
        ampB_succ, and_true]
      push_cast
      split_ifs <;> linear_combination (-1 : ℂ) * hK
    · simp [ck_f, ha]
  · have hmin : min (m : ℕ) N = m := min_eq_left (not_lt.mp hN)
    have hmin' : min (m : ℕ) (N + 1) = m := min_eq_left (by omega)
    simp [ck_f, ck_condI, hN, hmin, hmin']

/-- The base iterations on the start state. -/
private lemma ck_iters_f {C : Finset V} (hC : C.Nonempty) (x : V → Bool) (pt : V → V) (N : ℕ) :
    ck_iters x C pt N *ᵥ ck_psi0 C = ck_vec (ck_f (n := n) x C pt N) := by
  induction N with
  | zero =>
      rw [ck_iters, Matrix.one_mulVec, ck_psi0]
      congr 1
      funext a m d
      by_cases ha : a ∈ C
      · simp [ck_f, ha]
      · simp [ck_f, ha]
  | succ N ih => rw [ck_iters, ← Matrix.mulVec_mulVec, ih, ck_Imat_f hC]

/-- **The base on the blank registers** (some candidate): the amplitudes after `n` iterations,
clock value `m` having received exactly `m` Grover iterations. -/
private lemma ck_U0_e {C : Finset V} (hC : C.Nonempty) (x : V → Bool) (pt : V → V) :
    ck_U0 x C pt *ᵥ ck_e = ck_vec (ck_f (n := n) x C pt n) := by
  rw [ck_U0, ← Matrix.mulVec_mulVec, ck_Prepmat_e hC, ck_iters_f hC]

/-- Without candidates the base iterations fix the blank registers. -/
private lemma ck_iters_e (x : V → Bool) (C : Finset V) (pt : V → V) (N : ℕ) :
    ck_iters (n := n) x C pt N *ᵥ ck_e = ck_e := by
  induction N with
  | zero => rw [ck_iters, Matrix.one_mulVec]
  | succ N ih =>
      rw [ck_iters, ← Matrix.mulVec_mulVec, ih, ck_Imat, ← Matrix.mulVec_mulVec, ck_gad_e,
        ck_Dmat_e]

/-- Without candidates the base fixes the blank registers. -/
private lemma ck_U0_e_empty {C : Finset V} (hC : C = ∅) (x : V → Bool) (pt : V → V) :
    ck_U0 (n := n) x C pt *ᵥ ck_e = ck_e := by
  rw [ck_U0, ← Matrix.mulVec_mulVec, ck_Prepmat_e_empty hC, ck_iters_e]

/-- The final good flag: a good candidate with the dilution bit set. -/
private def ck_mkT (x : V → Bool) (C : Finset V) (pt : V → V) : ck_X V n → Bool :=
  ck_mk x C pt ck_condT

/-- The good part of the base output. -/
private lemma ck_goodPart_f (x : V → Bool) (C : Finset V) (pt : V → V) :
    goodPart (ck_mkT x C pt) (· = true) (ck_vec (ck_f (n := n) x C pt n))
      = ck_vec (fun a m d => if (a ∈ C ∧ x a = true ∧ x (pt a) = true) ∧ d = true
          then ck_f x C pt n a m d else 0) := by
  rw [ck_mkT, ck_goodPart_vec]
  congr 1
  funext a m d
  simp [ck_mk_beta, ck_condT]

/-- **The diluted good mass of the base is at least `1/4`** when some candidate is good and
`|C| ≤ (n+1)²` [library `quarter_le_sum_sin_sq`, `p₀ = 1/|C|`]. -/
private lemma ck_good_mass {C : Finset V} (x : V → Bool) (pt : V → V)
    (hg : ∃ a ∈ C, x a = true ∧ x (pt a) = true) (hL : (C.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2) :
    1 / 4 ≤ qNormSq (goodPart (ck_mkT x C pt) (· = true) (ck_vec (ck_f (n := n) x C pt n))) := by
  obtain ⟨a₀, ha₀, hg₀⟩ := hg
  have hC : C.Nonempty := ⟨a₀, ha₀⟩
  set Cg := C.filter fun a => x a = true ∧ x (pt a) = true with hCg
  have hCg1 : 1 ≤ Cg.card := Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hg₀⟩⟩
  have hCgC : Cg.card ≤ C.card := Finset.card_filter_le _ _
  set p := ck_p x C pt with hpdef
  rw [ck_goodPart_f, ck_qNormSq_vec]
  -- the squared amplitudes
  have h1 : ∀ a, ∑ m : Fin (n + 1), ∑ d : Bool, Complex.normSq
      (if (a ∈ C ∧ x a = true ∧ x (pt a) = true) ∧ d = true then ck_f x C pt n a m d else 0)
        = if a ∈ C ∧ x a = true ∧ x (pt a) = true then
            ∑ m : Fin (n + 1), ck_c0 n C * ck_c0 n C * (ampA p m * ampA p m) else 0 := by
    intro a
    by_cases hga : a ∈ C ∧ x a = true ∧ x (pt a) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hga)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmin : min (m : ℕ) n = m := min_eq_left (Nat.lt_succ_iff.mp m.isLt)
      obtain ⟨ha, hxa, hxb⟩ := hga
      rw [Fintype.sum_bool]
      simp [ck_f, ha, hxa, hxb, hmin, Complex.normSq_mul, p]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hga)]
      exact Finset.sum_eq_zero fun m _ => by simp [hga]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter fun a => a ∈ C ∧ x a = true ∧ x (pt a) = true) = Cg := by
    ext a
    simp [hCg]
  rw [hfilt, ← Finset.mul_sum]
  -- the trigonometric sum
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hCg1' : (1 : ℝ) ≤ Cg.card := by exact_mod_cast hCg1
  have hCgC' : (Cg.card : ℝ) ≤ C.card := by exact_mod_cast hCgC
  have hp_eq : p = (Cg.card / C.card : ℝ) / 2 := by
    rw [hpdef, ck_p, ← hCg]
    field_simp
  have hp0 : 0 ≤ p := by rw [hp_eq]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (Cg.card / C.card : ℝ) ≤ 1 := (div_le_one hCpos).mpr hCgC'
    linarith
  have hsqrt : 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt (1 / C.card) := by
    have hs : Real.sqrt C.card ≤ (n : ℝ) + 1 := by
      calc Real.sqrt C.card ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hL
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hs0 : 0 < Real.sqrt C.card := Real.sqrt_pos.mpr hCpos
    rw [Real.sqrt_div' _ hCpos.le, Real.sqrt_one, mul_one_div, le_div_iff₀ hs0, one_mul]
    push_cast
    exact hs
  have htrig := quarter_le_sum_sin_sq (p := (Cg.card / C.card : ℝ)) (p₀ := 1 / C.card)
    (m := n + 1) (by positivity) (div_le_div_of_nonneg_right hCg1' hCpos.le)
    ((div_le_one hCpos).mpr hCgC') hsqrt
  rw [← hp_eq] at htrig
  have hsum : ∑ m : Fin (n + 1), p * (ampA p m * ampA p m)
      = ∑ j ∈ Finset.range (n + 1), Real.sin ((2 * j + 1) * groverAngle p) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (ampA p j * ampA p j)) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_ampA_sq hp0 hp1 j]
    ring
  rw [← hsum, ← Finset.mul_sum] at htrig
  have hc0 := ck_c0_sq (n := n) hC
  have hpC : (Cg.card : ℝ) = 2 * C.card * p := by
    rw [hp_eq]
    field_simp
  have hS0 : 0 ≤ ∑ m : Fin (n + 1), ampA p m * ampA p m :=
    Finset.sum_nonneg fun m _ => mul_self_nonneg _
  rw [hpC]
  push_cast at htrig ⊢
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  -- `2|C| p c₀² Σ = (p Σ)/(n+1) ≥ 1/4`
  have key : 2 * C.card * p * (ck_c0 n C * ck_c0 n C * ∑ m : Fin (n + 1), ampA p m * ampA p m)
      = (p * ∑ m : Fin (n + 1), ampA p m * ampA p m) / (n + 1) := by
    rw [eq_div_iff hn1.ne']
    linear_combination (p * ∑ m : Fin (n + 1), ampA p m * ampA p m) * hc0
  rw [key, le_div_iff₀ hn1]
  linarith

end CkBase

/-! ## Grover's π/3 recursion and the final reflection -/

section CkLev

variable {H : Type} [Fintype H] [DecidableEq H]

/-- **Grover's π/3 recursion** [Gro05]: `U_{k+1} = U_k S₀ U_k† R_t U_k`. -/
private noncomputable def ck_lev (U0 Rt S0 : Matrix H H ℂ) : ℕ → Matrix H H ℂ
  | 0 => U0
  | k + 1 => ck_lev U0 Rt S0 k * (S0 * ((ck_lev U0 Rt S0 k)ᴴ * (Rt * ck_lev U0 Rt S0 k)))

/-- Every level is unitary. -/
private lemma ck_lev_mem {U0 Rt S0 : Matrix H H ℂ} (h0 : U0 ∈ Matrix.unitaryGroup H ℂ)
    (hR : Rt ∈ Matrix.unitaryGroup H ℂ) (hS : S0 ∈ Matrix.unitaryGroup H ℂ) (k : ℕ) :
    ck_lev U0 Rt S0 k ∈ Matrix.unitaryGroup H ℂ := by
  induction k with
  | zero => exact h0
  | succ k ih =>
      exact mul_mem ih (mul_mem hS (mul_mem (conjTranspose_mem_qUnitary ih) (mul_mem hR ih)))

/-- **The recursion cubes the failure**: the state stays `l g + μ b` with
`‖μ b‖² = ‖b‖^{2·3^k}`. -/
private lemma ck_lev_mulVec {U0 P : Matrix H H ℂ} (hU0 : U0 ∈ Matrix.unitaryGroup H ℂ)
    (hP : IsQProjector P) {e g b : H → ℂ} (he : IsQState e) (h0 : U0 *ᵥ e = g + b)
    (hg : P *ᵥ g = g) (hb : P *ᵥ b = 0) (k : ℕ) :
    ∃ l μ : ℂ, ck_lev U0 (ck_phase ck_omega P) (ck_phase ck_omega (ketbra e)) k *ᵥ e
      = l • g + μ • b ∧ qNormSq (μ • b) = qNormSq b ^ 3 ^ k := by
  induction k with
  | zero =>
      refine ⟨1, 1, ?_, ?_⟩
      · rw [one_smul, one_smul]
        exact h0
      · rw [one_smul, pow_zero, pow_one]
  | succ k ih =>
      obtain ⟨l, μ, h, hn⟩ := ih
      have hUk := ck_lev_mem hU0 (ck_phase_mem_unitaryGroup ck_omega_star hP)
        (ck_phase_mem_unitaryGroup ck_omega_star (isQProjector_ketbra he)) k
      have hstep := ck_pi3_step hUk hP he h
        (by rw [Matrix.mulVec_smul, hg]) (by rw [Matrix.mulVec_smul, hb, smul_zero])
        ck_omega_sq
      refine ⟨(ck_omega * qNormSq (μ • b) - 1 + ck_omega) * l,
        ck_omega * qNormSq (μ • b) * μ, ?_, ?_⟩
      · rw [ck_lev, hstep, smul_smul, smul_smul]
      · rw [← smul_smul, qNormSq_smul, hn, Complex.normSq_mul, ck_omega_normSq,
          Complex.normSq_ofReal, pow_succ, pow_mul]
        ring

/-- **The final reflection** `U† S U`, `S = 1 − 2P`: if `U e = l g + μ b` with `P g = g` and
`P b = 0`, then `U† S U e = −e + 2 U†(μ b)`. -/
private lemma ck_final {U P : Matrix H H ℂ} (hU : U ∈ Matrix.unitaryGroup H ℂ) {e g b : H → ℂ}
    {l μ : ℂ} (hUe : U *ᵥ e = l • g + μ • b) (hg : P *ᵥ g = g) (hb : P *ᵥ b = 0) :
    (Uᴴ * (ck_phase (-1) P * U)) *ᵥ e = -e + (2 : ℂ) • (Uᴴ *ᵥ (μ • b)) := by
  have hS : ck_phase (-1) P *ᵥ (l • g + μ • b) = -(l • g + μ • b) + (2 : ℂ) • (μ • b) := by
    rw [ck_phase_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hg, hb]
    module
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUe, hS, Matrix.mulVec_add,
    Matrix.mulVec_neg, ← hUe, Matrix.mulVec_mulVec, conjTranspose_mul_self_of_unitary hU,
    Matrix.one_mulVec, Matrix.mulVec_smul]

end CkLev

/-! ## The check on one configuration -/

section CkCore

variable {n : ℕ}

/-- The oracle on the query registers is unitary. -/
private lemma ck_Omat_mem (x : V → Bool) :
    ck_Omat (fun q : V × ck_E V n => x q.1) ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The remap and move is unitary. -/
private lemma ck_Kmat_mem (C : Finset V) (pt : V → V) :
    ck_Kmat (n := n) C pt ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The conditional answer phase is unitary. -/
private lemma ck_Phmat_mem {φ : ℂ} (hφ : star φ * φ = 1) (cond : Fin (n + 1) → Bool → Bool) :
    ck_Phmat (V := V) φ cond ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  ck_phase_mem_unitaryGroup hφ (ck_isQProjector_flagProj _)

/-- The gadget is unitary. -/
private lemma ck_gad_mem (x : V → Bool) (C : Finset V) (pt : V → V) {φ : ℂ}
    (hφ : star φ * φ = 1) (cond : Fin (n + 1) → Bool → Bool) :
    ck_gad x C pt φ cond ∈ Matrix.unitaryGroup (ck_X V n) ℂ := by
  have hO := ck_Omat_mem (n := n) x
  have hK := ck_Kmat_mem (n := n) C pt
  exact mul_mem hO (mul_mem hK (mul_mem hO (mul_mem (ck_Phmat_mem hφ cond)
    (mul_mem hO (mul_mem hK hO)))))

/-- The base iterations are unitary. -/
private lemma ck_iters_mem (x : V → Bool) (C : Finset V) (pt : V → V) (N : ℕ) :
    ck_iters (n := n) x C pt N ∈ Matrix.unitaryGroup (ck_X V n) ℂ := by
  induction N with
  | zero => exact one_mem_qUnitary
  | succ N ih =>
      exact mul_mem (mul_mem (ck_Dmat_mem C N) (ck_gad_mem x C pt ck_neg_one_star _)) ih

/-- The base is unitary. -/
private lemma ck_U0_mem (x : V → Bool) (C : Finset V) (pt : V → V) :
    ck_U0 (n := n) x C pt ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  mul_mem (ck_iters_mem x C pt n) (ck_Prepmat_mem C)

/-- `S₀`: the phase `ω` on the blank query registers. -/
private noncomputable def ck_S0 : Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_phase ck_omega (ketbra ck_e)

/-- `S₀` is unitary. -/
private lemma ck_S0_mem : ck_S0 (V := V) (n := n) ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  ck_phase_mem_unitaryGroup ck_omega_star (isQProjector_ketbra ck_isQState_e)

/-- The level-`M` search on one configuration. -/
private noncomputable def ck_UM (x : V → Bool) (C : Finset V) (pt : V → V) (M : ℕ) :
    Matrix (ck_X V n) (ck_X V n) ℂ :=
  ck_lev (ck_U0 x C pt) (ck_gad x C pt ck_omega ck_condT) ck_S0 M

/-- The level-`M` search is unitary. -/
private lemma ck_UM_mem (x : V → Bool) (C : Finset V) (pt : V → V) (M : ℕ) :
    ck_UM (n := n) x C pt M ∈ Matrix.unitaryGroup (ck_X V n) ℂ :=
  ck_lev_mem (ck_U0_mem x C pt) (ck_gad_mem x C pt ck_omega_star _) ck_S0_mem M

/-- **The check on one configuration**: `U_M† S U_M`. -/
private noncomputable def ck_Kop (x : V → Bool) (C : Finset V) (pt : V → V) (M : ℕ) :
    Matrix (ck_X V n) (ck_X V n) ℂ :=
  (ck_UM x C pt M)ᴴ * (ck_gad x C pt (-1) ck_condT * ck_UM x C pt M)

/-- **The check on one configuration, on the blank registers**: exactly the identity if no
candidate is good, and within `2 (3/4)^{3^M/2}` of `−1` otherwise. -/
private lemma ck_core (x : V → Bool) (C : Finset V) (pt : V → V) (M : ℕ)
    (hL : (C.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2) :
    qNorm (ck_Kop (n := n) x C pt M *ᵥ ck_e
        - (if ∃ a ∈ C, x a = true ∧ x (pt a) = true then -ck_e else ck_e))
      ≤ 2 * Real.sqrt ((3 / 4 : ℝ) ^ 3 ^ M) := by
  set ψ := ck_U0 (n := n) x C pt *ᵥ ck_e with hψ
  set g := goodPart (ck_mkT x C pt) (· = true) ψ with hgdef
  set b := badPart (ck_mkT x C pt) (· = true) ψ with hbdef
  have h0 : ck_U0 x C pt *ᵥ ck_e = g + b := (goodPart_add_badPart _ _ ψ).symm
  have hg : flagProj (ck_mkT x C pt) *ᵥ g = g := by
    rw [flagProj_mulVec, hgdef, goodPart_goodPart]
  have hb : flagProj (ck_mkT x C pt) *ᵥ b = 0 := by
    rw [flagProj_mulVec, hbdef, goodPart_badPart]
  have hP := ck_isQProjector_flagProj (ck_mkT (n := n) x C pt)
  obtain ⟨l, μ, hrun, hnorm⟩ := ck_lev_mulVec (ck_U0_mem x C pt) hP ck_isQState_e h0 hg hb M
  have hUM := ck_UM_mem (n := n) x C pt M
  have hrun' : ck_UM x C pt M *ᵥ ck_e = l • g + μ • b := by
    rw [ck_UM, ck_gad_eq, ← hrun]
    rfl
  have hfin : ck_Kop x C pt M *ᵥ ck_e = -ck_e + (2 : ℂ) • ((ck_UM x C pt M)ᴴ *ᵥ (μ • b)) := by
    rw [ck_Kop, ck_gad_eq]
    exact ck_final hUM hrun' hg hb
  split_ifs with hm
  · -- a good candidate: the error is `2 U†(μ b)`
    have hC : C.Nonempty := by
      obtain ⟨a, ha, -⟩ := hm
      exact ⟨a, ha⟩
    have hψ1 : IsQState ψ := IsQState.mulVec (ck_U0_mem x C pt) ck_isQState_e
    have hsplit := groverSplit_parts (ck_mkT (n := n) x C pt) (· = true) hψ1
    have hgm : 1 / 4 ≤ qNormSq g := by
      rw [hgdef, hψ, ck_U0_e hC]
      exact ck_good_mass x pt hm hL
    have hb34 : qNormSq b ≤ 3 / 4 := by
      have := hsplit.qNormSq_bad
      rw [← hgdef, ← hbdef] at this
      linarith
    rw [hfin, sub_neg_eq_add, neg_add_cancel_comm, qNorm_smul,
      qNorm_mulVec (conjTranspose_mem_qUnitary hUM), qNorm, hnorm]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (pow_le_pow_left₀ (qNormSq_nonneg b) hb34 _)) (by norm_num)
  · -- no good candidate: the good part vanishes and the check is the identity
    have hg0 : g = 0 := by
      rw [hgdef, hψ]
      rcases C.eq_empty_or_nonempty with hC | hC
      · rw [ck_U0_e_empty hC]
        funext p
        rw [goodPart_apply]
        by_cases hp : p = (none, none)
        · subst hp
          simp [ck_mkT, ck_mk_blank]
        · simp [ck_e, hp]
      · rw [ck_U0_e hC, ck_goodPart_f]
        have : (fun a m d => if (a ∈ C ∧ x a = true ∧ x (pt a) = true) ∧ d = true
            then ck_f (n := n) x C pt n a m d else 0) = fun _ _ _ => 0 := by
          funext a m d
          have : ¬ ((a ∈ C ∧ x a = true ∧ x (pt a) = true) ∧ d = true) := fun h =>
            hm ⟨a, h.1.1, h.1.2⟩
          simp [this]
        rw [this]
        funext p
        rcases p with ⟨_ | ⟨a, m, d, _ | v⟩, _ | t⟩ <;> rfl
    rw [hg0, smul_zero, zero_add] at hrun'
    rw [hfin, ← hrun', Matrix.mulVec_mulVec, conjTranspose_mul_self_of_unitary hUM,
      Matrix.one_mulVec]
    have : -ck_e + (2 : ℂ) • ck_e - ck_e = (0 : ck_X V n → ℂ) := by module
    rw [this, qNorm_zero]
    positivity

end CkCore

/-! ## The check routine -/

section CkRoutine

variable (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {s n : ℕ}

/-- The candidates of a list: the labels of `A` with a partner. -/
private def ck_C (y : Fin s → Option V) : Finset V :=
  A.filter fun a => (listPartner G B y a).isSome

/-- The partner of a candidate. -/
private def ck_pt (y : Fin s → Option V) (a : V) : V := (listPartner G B y a).getD a

/-- **Marked configurations are those with a good candidate.** -/
private lemma ck_listMarked_iff (x : V → Bool) (u : ListConf V s) :
    listMarked G A B x u ↔ ∃ a ∈ ck_C G A B u.1, x a = true ∧ x (ck_pt G B u.1 a) = true := by
  constructor
  · rintro ⟨a, ha, hxa, b, hb, hxb⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by simp [hb]⟩, hxa, by simp [ck_pt, hb, hxb]⟩
  · rintro ⟨a, ha, hxa, hxb⟩
    obtain ⟨haA, hsome⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨a, haA, hxa, b, hb, by simpa [ck_pt, hb] using hxb⟩

/-- A configuration-controlled family of query-register unitaries, as a zero-query routine. -/
private noncomputable def ck_liftR (K : ListConf V s → Matrix (ck_X V n) (ck_X V n) ℂ)
    (hK : ∀ u, K u ∈ Matrix.unitaryGroup (ck_X V n) ℂ) :
    QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  QRoutine.ofUnitary (ck_blk K) (ck_blk_mem hK)

/-- The remap and move, controlled on the configuration. -/
private noncomputable def ck_KR : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  ck_liftR (fun u => ck_Kmat (ck_C G A B u.1) (ck_pt G B u.1)) fun _ => ck_Kmat_mem _ _

/-- The conditional answer phase. -/
private noncomputable def ck_PhR (φ : ℂ) (hφ : star φ * φ = 1)
    (cond : Fin (n + 1) → Bool → Bool) : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  ck_liftR (fun _ => ck_Phmat φ cond) fun _ => ck_Phmat_mem hφ cond

/-- **The AND gadget routine** (four queries). -/
private noncomputable def ck_gadR (φ : ℂ) (hφ : star φ * φ = 1)
    (cond : Fin (n + 1) → Bool → Bool) : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  (((((QRoutine.query.comp (ck_KR G A B)).comp QRoutine.query).comp (ck_PhR φ hφ cond)).comp
    QRoutine.query).comp (ck_KR G A B)).comp QRoutine.query

/-- The query routine is controlled on nothing. -/
private lemma ck_query_run (x : V → Bool) :
    (QRoutine.query : QRoutine (V × ck_E V n) Bool (ListConf V s)).run (fun p => x p.1)
      = ck_blk (fun _ => ck_Omat (fun q : V × ck_E V n => x q.1)) := by
  rw [QRoutine.query_run, ck_oracleMat_eq]

/-- The gadget routine is the gadget on every configuration. -/
private lemma ck_gadR_run (φ : ℂ) (hφ : star φ * φ = 1) (cond : Fin (n + 1) → Bool → Bool)
    (x : V → Bool) :
    (ck_gadR G A B (s := s) φ hφ cond).run (fun p => x p.1)
      = ck_blk (fun u => ck_gad x (ck_C G A B u.1) (ck_pt G B u.1) φ cond) := by
  simp only [ck_gadR, QRoutine.comp_run, ck_query_run, ck_KR, ck_PhR, ck_liftR,
    QRoutine.ofUnitary_run, ck_blk_mul]
  rfl

/-- The diffusion of the `N`-th iteration, controlled on the configuration. -/
private noncomputable def ck_DR (N : ℕ) : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  ck_liftR (fun u => ck_Dmat (ck_C G A B u.1) N) fun _ => ck_Dmat_mem _ N

/-- The `N`-th base iteration (four queries). -/
private noncomputable def ck_IterR (N : ℕ) : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  (ck_gadR G A B (-1) ck_neg_one_star (ck_condI N)).comp (ck_DR G A B N)

/-- The first `N` base iterations. -/
private noncomputable def ck_itersR : ℕ → QRoutine (V × ck_E V n) Bool (ListConf V s)
  | 0 => QRoutine.identity
  | N + 1 => (ck_itersR N).comp (ck_IterR G A B N)

/-- The first `N` base iterations make `4N` queries. -/
private lemma ck_itersR_len (N : ℕ) : (ck_itersR G A B (s := s) (n := n) N).len = 4 * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      change (ck_itersR G A B N).len + (4 + 0) = 4 * (N + 1)
      rw [ih]
      ring

/-- The base iterations on every configuration. -/
private lemma ck_itersR_run (x : V → Bool) (N : ℕ) :
    (ck_itersR G A B (s := s) (n := n) N).run (fun p => x p.1)
      = ck_blk (fun u => ck_iters x (ck_C G A B u.1) (ck_pt G B u.1) N) := by
  induction N with
  | zero =>
      rw [ck_itersR, QRoutine.identity_run]
      exact ck_blk_one.symm
  | succ N ih =>
      rw [ck_itersR, QRoutine.comp_run, ih, ck_IterR, QRoutine.comp_run, ck_gadR_run, ck_DR,
        ck_liftR, QRoutine.ofUnitary_run, ck_blk_mul, ck_blk_mul]
      rfl

/-- The preparation, controlled on the configuration. -/
private noncomputable def ck_PrepR : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  ck_liftR (fun u => ck_Prepmat (ck_C G A B u.1)) fun _ => ck_Prepmat_mem _

/-- **The base routine** `U₀`: `4n` queries. -/
private noncomputable def ck_U0R : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  (ck_PrepR G A B).comp (ck_itersR G A B n)

/-- The base routine on every configuration. -/
private lemma ck_U0R_run (x : V → Bool) :
    (ck_U0R G A B (s := s) (n := n)).run (fun p => x p.1)
      = ck_blk (fun u => ck_U0 x (ck_C G A B u.1) (ck_pt G B u.1)) := by
  rw [ck_U0R, QRoutine.comp_run, ck_itersR_run, ck_PrepR, ck_liftR, QRoutine.ofUnitary_run,
    ck_blk_mul]
  rfl

/-- `S₀`, controlled on nothing. -/
private noncomputable def ck_S0R : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  ck_liftR (fun _ => ck_S0) fun _ => ck_S0_mem

/-- **The π/3 recursion** as routines: `U_{k+1} = U_k ; R_t ; U_k⁻¹ ; S₀ ; U_k`. -/
private noncomputable def ck_levR : ℕ → QRoutine (V × ck_E V n) Bool (ListConf V s)
  | 0 => ck_U0R G A B
  | k + 1 => ((((ck_levR k).comp (ck_gadR G A B ck_omega ck_omega_star ck_condT)).comp
      (ck_levR k).inv).comp (ck_S0R (V := V))).comp (ck_levR k)

/-- `len(U_k) + 2 = 3^k (4n + 2)`. -/
private lemma ck_levR_len (k : ℕ) :
    (ck_levR G A B (s := s) (n := n) k).len + 2 = 3 ^ k * (4 * n + 2) := by
  induction k with
  | zero =>
      change (0 + (ck_itersR G A B n).len) + 2 = 1 * (4 * n + 2)
      rw [ck_itersR_len]
      ring
  | succ k ih =>
      change (ck_levR G A B k).len + 4 + (ck_levR G A B k).inv.len + 0
        + (ck_levR G A B k).len + 2 = 3 ^ (k + 1) * (4 * n + 2)
      rw [QRoutine.inv_len, pow_succ]
      nlinarith [ih]

/-- The recursion on every configuration. -/
private lemma ck_levR_run (x : V → Bool) (k : ℕ) :
    (ck_levR G A B (s := s) (n := n) k).run (fun p => x p.1)
      = ck_blk (fun u => ck_lev (ck_U0 x (ck_C G A B u.1) (ck_pt G B u.1))
          (ck_gad x (ck_C G A B u.1) (ck_pt G B u.1) ck_omega ck_condT) ck_S0 k) := by
  induction k with
  | zero => exact ck_U0R_run G A B x
  | succ k ih =>
      rw [ck_levR, QRoutine.comp_run, QRoutine.comp_run, QRoutine.comp_run, QRoutine.comp_run,
        QRoutine.inv_run, ih, ck_gadR_run, ck_S0R, ck_liftR, QRoutine.ofUnitary_run,
        ck_blk_conjTranspose, ck_blk_mul, ck_blk_mul, ck_blk_mul, ck_blk_mul]
      rfl

/-- **The check routine** `U_M† S U_M`. -/
private noncomputable def ck_markR (M : ℕ) : QRoutine (V × ck_E V n) Bool (ListConf V s) :=
  ((ck_levR G A B M).comp (ck_gadR G A B (-1) ck_neg_one_star ck_condT)).comp (ck_levR G A B M).inv

/-- The check routine on every configuration. -/
private lemma ck_markR_run (x : V → Bool) (M : ℕ) :
    (ck_markR G A B (s := s) (n := n) M).run (fun p => x p.1)
      = ck_blk (fun u => ck_Kop x (ck_C G A B u.1) (ck_pt G B u.1) M) := by
  rw [ck_markR, QRoutine.comp_run, QRoutine.comp_run, QRoutine.inv_run, ck_levR_run,
    ck_gadR_run, ck_blk_conjTranspose, ck_blk_mul, ck_blk_mul]
  rfl

end CkRoutine

/-! ## The check interface -/

/-- `2 (3/4)^{3^M/2} ≤ η` for `M = checkLevels η`. -/
private lemma ck_levels_bound {η : ℝ} (hη0 : 0 < η) :
    2 * Real.sqrt ((3 / 4 : ℝ) ^ 3 ^ checkLevels η) ≤ η := by
  set N := ⌈2 * Real.log (2 / η) / Real.log (4 / 3)⌉₊
  have hN3 : N ≤ 3 ^ checkLevels η := Nat.le_pow_clog (by norm_num) N
  have h1 : (3 / 4 : ℝ) ^ 3 ^ checkLevels η ≤ (3 / 4) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN3
  have hl : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hNge : 2 * Real.log (2 / η) ≤ N * Real.log (4 / 3) := by
    rw [← div_le_iff₀ hl]
    exact Nat.le_ceil _
  have h2 : (3 / 4 : ℝ) ^ N ≤ (η / 2) ^ 2 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have e1 : Real.log (3 / 4) = -Real.log (4 / 3) := by
      rw [← Real.log_inv]
      norm_num
    have e2 : Real.log (η / 2) = -Real.log (2 / η) := by
      rw [← Real.log_inv, inv_div]
    rw [e1, e2]
    push_cast
    linarith
  calc 2 * Real.sqrt ((3 / 4 : ℝ) ^ 3 ^ checkLevels η)
      ≤ 2 * Real.sqrt ((η / 2) ^ 2) := by
        gcongr
        exact h1.trans h2
    _ = η := by
        rw [Real.sqrt_sq (by positivity)]
        ring

/-- The check: a finite pointed `E` chosen before the input, and a routine of at
most `checkLen a η` queries within `η‖φ‖` of the phase flip of `listMarked` on **every** vector
with blank query registers. -/
private theorem ck_lw_check (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (s : ℕ)
    {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Inhabited E)
      (markV : QRoutine (V × E) Bool (ListConf V s)),
      markV.len ≤ checkLen A.card η ∧
      ∀ (x : V → Bool) (φ : QBasis (V × E) Bool (ListConf V s) → ℂ),
        SuppIn {p | p.1 = none ∧ p.2.1 = none} φ →
        qNorm (markV.run (fun p => x p.1) *ᵥ φ -
            phaseFlip (fun p : QBasis (V × E) Bool (ListConf V s) => p.2.2)
              (listMarked G A B x) φ)
          ≤ η * qNorm φ := by
  -- only `0 < η` is needed; `η ≤ 1` is part of the frozen interface
  have hη : 0 < η ∧ η ≤ 1 := ⟨hη0, hη1⟩
  refine ⟨ck_E V (⌈Real.sqrt A.card⌉₊ - 1), inferInstance, inferInstance, inferInstance,
    ck_markR G A B (s := s) (n := ⌈Real.sqrt A.card⌉₊ - 1) (checkLevels η), ?_, ?_⟩
  · -- the length: `2 len(U_M) + 4`
    have hlev := ck_levR_len G A B (s := s) (n := ⌈Real.sqrt A.card⌉₊ - 1) (checkLevels η)
    change (ck_levR G A B (checkLevels η)).len + 4 + (ck_levR G A B (checkLevels η)).inv.len
      ≤ checkLen A.card η
    rw [QRoutine.inv_len, checkLen]
    have hT : 1 ≤ 3 ^ checkLevels η := Nat.one_le_pow _ _ (by norm_num)
    generalize 3 ^ checkLevels η = T at hlev hT ⊢
    generalize (ck_levR G A B (s := s) (n := ⌈Real.sqrt A.card⌉₊ - 1) (checkLevels η)).len
      = L at hlev ⊢
    generalize ⌈Real.sqrt A.card⌉₊ - 1 = n at hlev ⊢
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith [hlev]
  · intro x φ hφ
    rw [ck_markR_run]
    refine ck_blk_close _ (listMarked G A B x) hη.1.le (fun u => ?_) φ hφ
    have hiff := ck_listMarked_iff G A B x u
    have hL : ((ck_C G A B u.1).card : ℝ) ≤ (((⌈Real.sqrt A.card⌉₊ - 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have hCA : (ck_C G A B u.1).card ≤ A.card := Finset.card_filter_le _ _
      have hc : ⌈Real.sqrt A.card⌉₊ ≤ (⌈Real.sqrt A.card⌉₊ - 1) + 1 := by omega
      have hc' : Real.sqrt A.card ≤ (((⌈Real.sqrt A.card⌉₊ - 1 : ℕ) : ℝ) + 1) := by
        have := Nat.le_ceil (Real.sqrt A.card)
        have hc'' : ((⌈Real.sqrt A.card⌉₊ : ℕ) : ℝ) ≤ ((⌈Real.sqrt A.card⌉₊ - 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
        push_cast at hc''
        linarith
      calc ((ck_C G A B u.1).card : ℝ) ≤ A.card := by exact_mod_cast hCA
        _ = Real.sqrt A.card ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc' 2
    have hcore := ck_core x (ck_C G A B u.1) (ck_pt G B u.1) (checkLevels η) hL
    rw [if_congr hiff rfl rfl]
    exact hcore.trans (ck_levels_bound hη.1)

/-! ## The walk contract, piece by piece

The chain and its gap on all configurations, the update and setup routines over any finite
pointed `E`, and the check, which chooses `E`. -/

/-- The refresh chain is an ideal walk chain once some label of `B` is marked. -/
private theorem lw_chain (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (hr : 0 < (markedIn B x).card) :
    ∃ Q : WalkChain (ListConf V s), Q.P = listP B x ∧ Q.π = listπ B x := by
  exact ch_lw_chain B x hs hr

/-- The absolute gap `1/s` of the refresh chain on all configurations. -/
private theorem lw_gap (B : Finset V) (x : V → Bool) {s : ℕ} (hs : 0 < s)
    (Q : WalkChain (ListConf V s))
    (hP : Q.P = listP B x) (hπ : Q.π = listπ B x) (y : ListConf V s → ℂ)
    (hy : qInner Q.r y = 0) :
    qNormSq (Q.disc *ᵥ y) ≤ (1 - 1 / (s : ℝ)) ^ 2 * qNormSq y := by
  exact ch_lw_gap B x hs Q hP hπ y hy

/-- The update routines over `V × E` for any finite pointed `E`: lengths,
structure on every input, and rows within `η` of `c` times the ideal rows on every input with
`r ≤ 2r̂ ≤ 4r`, for one common phase `c`. -/
private theorem lw_update (B : Finset V) {s rh : ℕ} (hs : 0 < s) (hr : 0 < rh) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E] :
    ∃ updA updB : QRoutine (V × E) Bool (ListConf V s × Option (ListConf V s)),
      updA.len ≤ prepBudget B.card rh η ∧ updB.len ≤ prepBudget B.card rh η ∧
      ∀ x : V → Bool,
        updA.run (fun p => x p.1) * flagProj QbSys = flagProj QbSys * updA.run (fun p => x p.1) ∧
        updB.run (fun p => x p.1) * flagProj QbSys = flagProj QbSys * updB.run (fun p => x p.1) ∧
        (∀ u, SuppIn {q | QbSys q = true} (updA.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        (∀ u, SuppIn {q | QbSys q = true} (updB.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        (∀ u, SuppIn {q | q.2.2.1 = u} (updA.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        (∀ u, SuppIn {q | q.2.2.2 = some u} (updB.run (fun p => x p.1) *ᵥ qBasis (vertE u))) ∧
        ((markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
          ∃ c : ℂ, ‖c‖ = 1 ∧
            ∀ Q : WalkChain (ListConf V s), Q.P = listP B x →
              (∀ u, qNorm (updA.run (fun p => x p.1) *ᵥ qBasis (vertE u) - c • idealRowA Q u)
                ≤ η) ∧
              (∀ v, qNorm (updB.run (fun p => x p.1) *ᵥ qBasis (vertE v) - c • idealRowB Q v)
                ≤ η)) := by
  exact up_lw_update B hs hr hη0 hη1 E

/-- The setup routine over `V × E` for any finite pointed `E`: a uniform position
and `s` preparations at precision `η/s`, within `η` of `c₀ √π` on every input with
`r ≤ 2r̂ ≤ 4r` (`c₀ = c_setup^s`). -/
private theorem lw_setup (B : Finset V) {s rh : ℕ} (hs : 0 < s) (hr : 0 < rh) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E] :
    ∃ (prepV : QRoutine (V × E) Bool (ListConf V s))
      (initV : QBasis (V × E) Bool (ListConf V s) → ℂ),
      IsQState initV ∧ prepV.len ≤ s * prepBudget B.card rh (η / s) ∧
      ∀ x : V → Bool, (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧
          ∀ Q : WalkChain (ListConf V s), Q.π = listπ B x →
            qNorm (prepV.run (fun p => x p.1) *ᵥ initV - c₀ • idealPrep Q) ≤ η := by
  exact su_lw_setup B hs hr hη0 hη1 E

/-- The check: a finite pointed `E` chosen before the input, and a routine of at
most `checkLen a η` queries within `η‖φ‖` of the phase flip of `listMarked` on **every** vector
with blank query registers. -/
private theorem lw_check (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (s : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Inhabited E)
      (markV : QRoutine (V × E) Bool (ListConf V s)),
      markV.len ≤ checkLen A.card η ∧
      ∀ (x : V → Bool) (φ : QBasis (V × E) Bool (ListConf V s) → ℂ),
        SuppIn {p | p.1 = none ∧ p.2.1 = none} φ →
        qNorm (markV.run (fun p => x p.1) *ᵥ φ -
            phaseFlip (fun p : QBasis (V × E) Bool (ListConf V s) => p.2.2)
              (listMarked G A B x) φ)
          ≤ η * qNorm φ := by
  exact ck_lw_check G A B s hη0 hη1

private theorem lw_exists_listWalk (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {s rh : ℕ}
    (hs : 0 < s) (hr : 0 < rh) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (S : WalkSetup (V × E) Bool (ListConf V s)),
      S.T = ⌈2 * Real.sqrt s⌉₊ ∧
      S.prepV.len ≤ s * prepBudget B.card rh (η / s) ∧
      S.updA.len ≤ prepBudget B.card rh η ∧ S.updB.len ≤ prepBudget B.card rh η ∧
      S.markV.len ≤ checkLen A.card η ∧
      ∀ x : V → Bool, (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        ∃ (Q : WalkChain (ListConf V s)) (c c₀ : ℂ), Q.P = listP B x ∧ Q.π = listπ B x ∧
          ApproxWalkOK S (fun p => x p.1) Q (listMarked G A B x) c c₀ (1 / (s : ℝ)) η := by
  obtain ⟨E, _, _, _, markV, hmlen, hmark⟩ := lw_check G A B s hη0 hη1
  obtain ⟨updA, updB, hAlen, hBlen, hupd⟩ := lw_update B hs hr hη0 hη1 E
  obtain ⟨prepV, initV, hinit, hplen, hprep⟩ := lw_setup B hs hr hη0 hη1 E
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hT0 : 0 < ⌈2 * Real.sqrt s⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hT : 4 ≤ (⌈2 * Real.sqrt s⌉₊ : ℝ) ^ 2 * (1 / (s : ℝ)) := by
    have h1 : 2 * Real.sqrt s ≤ (⌈2 * Real.sqrt s⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 * Real.sqrt s) ^ 2 = 4 * s := by rw [mul_pow, Real.sq_sqrt hs'.le]; ring
    have h3 : 4 * (s : ℝ) ≤ (⌈2 * Real.sqrt s⌉₊ : ℝ) ^ 2 := by
      rw [← h2]; exact pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_one_div, le_div_iff₀ hs']
    exact h3
  let S : WalkSetup (V × E) Bool (ListConf V s) :=
    { prepV := prepV, initV := initV, hinit := hinit, updA := updA, updB := updB, markV := markV
      r := 0, D := 0, δ := 1 / (s : ℝ), T := ⌈2 * Real.sqrt s⌉₊, hT0 := hT0, hT := hT }
  refine ⟨E, inferInstance, inferInstance, S, rfl, hplen, hAlen, hBlen, hmlen,
    fun x hr1 hr2 => ?_⟩
  have hcard : 0 < (markedIn B x).card := by omega
  obtain ⟨Q, hP, hπ⟩ := lw_chain B x hs hcard
  obtain ⟨hAc, hBc, hAs, hBs, hAb, hBb, hclose⟩ := hupd x
  obtain ⟨c, hc, hrows⟩ := hclose hr1 hr2
  obtain ⟨c₀, hc₀, hp⟩ := hprep x hr1 hr2
  obtain ⟨hrA, hrB⟩ := hrows Q hP
  refine ⟨Q, c, c₀, hP, hπ, ?_⟩
  exact
    { c_norm := hc
      c₀_norm := hc₀
      δ_pos := by positivity
      δ_le := by rw [div_le_one hs']; exact Nat.one_le_cast.mpr hs
      gap := fun y hy => lw_gap B x hs Q hP hπ y hy
      hT := hT
      a_supp := hAs
      b_supp := hBs
      a_block := hAb
      b_block := hBb
      updA_comm := hAc
      updB_comm := hBc
      prep_close := hp Q hπ
      rowA_close := hrA
      rowB_close := hrB
      mark_close := hmark x }

/-- **The list walk** [CGKLPZ26, Lemma 2.8 and Algorithm 12]: routines chosen before the input,
over the copied labels `V × E`, with the stated lengths, such that on every input with
`r ≤ 2r̂` and `r̂ ≤ 2r` they satisfy the approximate walk contract for the refresh chain on **all**
configurations, the collision-certifying marked set, gap `1/s` and error `η`. -/
theorem exists_listWalk (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {s rh : ℕ}
    (hs : 0 < s) (hr : 0 < rh) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (S : WalkSetup (V × E) Bool (ListConf V s)),
      S.T = ⌈2 * Real.sqrt s⌉₊ ∧
      S.prepV.len ≤ s * prepBudget B.card rh (η / s) ∧
      S.updA.len ≤ prepBudget B.card rh η ∧ S.updB.len ≤ prepBudget B.card rh η ∧
      S.markV.len ≤ checkLen A.card η ∧
      ∀ x : V → Bool, (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        ∃ (Q : WalkChain (ListConf V s)) (c c₀ : ℂ), Q.P = listP B x ∧ Q.π = listπ B x ∧
          ApproxWalkOK S (fun p => x p.1) Q (listMarked G A B x) c c₀ (1 / (s : ℝ)) η := by
  exact lw_exists_listWalk G A B hs hr hη0 hη1

end QuantumQueryProblems.GraphCollision.Upper
