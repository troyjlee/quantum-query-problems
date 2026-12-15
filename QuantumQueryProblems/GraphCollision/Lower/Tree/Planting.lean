import QuantumQueryProblems.GraphCollision.Lower.Tree.TreeBasis

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Physical planting and correction maps

A column of B* has the planted point in the physical marked state. The
remaining factors agree with the positive basis. In C* a free inactive
sibling is returned to the default superposition, a free zero label is
returned to the default superposition and the planted label is excited.
The positive and negative reads are defined on ordinary bit strings.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

/-- The negative all-default input direction. -/
def defaultFactor (p r s : ℝ) (_ : Unit) : A ⊕ Register X Y → Bool → ℝ :=
  Sum.elim (fun _ => rot p false) (fun h => rot (bias r s h) false)

theorem default_iso {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let R := prodMat (defaultFactor (A := A) (X := X) (Y := Y) p r s)
    Rᵀ * R = 1 := by
  refine prodMat_iso _ ?_ (fun x y h => (h (Subsingleton.elim x y)).elim)
  rintro _ (_ | (_ | _)) <;>
    simp only [defaultFactor, bias, Sum.elim_inl, Sum.elim_inr, rot_inner hp hp',
      rot_inner hr hr', rot_inner hs hs', ite_true]

namespace Design

variable (D : Design A X Y)

/-- In physical coordinates the planted row is marked with certainty. -/
def plantFactor (p r s : ℝ) (e : D.edges) (j : D.Row e) : A ⊕ Register X Y → Bool → ℝ :=
  Sum.elim (fun a => if a = e.1.1 then (fun b => if b then 1 else 0)
    else rot p (j.1.1 a).isSome)
    ((D.positive e).hidden (bias r s) j)

/-- The correction retains all hidden bits forced by the unplanted assignment. -/
def corrFactor (p r s : ℝ) (e : D.edges) (j : D.Row e) : A ⊕ Register X Y → Bool → ℝ := by
  classical
  exact Sum.elim (fun a => rot p (j.1.1 a).isSome) fun h =>
    if h = Sum.inr e.1.2 then rot s true else
    if D.req e.1.1 e.1.2.1 h false ∧ ¬ D.negative.forced j.1.1 h false then
      rot (bias r s h) false
    else (D.positive e).hidden (bias r s) j h

def plant (p r s : ℝ) (e : D.edges) : Matrix (StringIdx A X Y) (D.Row e) ℝ :=
  prodMat (D.plantFactor p r s e)

def correction (p r s : ℝ) (e : D.edges) : Matrix (StringIdx A X Y) (D.Row e) ℝ :=
  prodMat (D.corrFactor p r s e)

/-- Excitation of the planted label annihilates the entire default direction. -/
theorem correction_empty {p r s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.correction p r s e)ᵀ * prodMat (defaultFactor (A := A) (X := X) (Y := Y) p r s) = 0 := by
  ext j _
  rw [correction, prodMat_inner, Matrix.zero_apply]
  refine prod_eq_zero (mem_univ (Sum.inr (Sum.inr e.1.2))) ?_
  simpa only [corrFactor, defaultFactor, bias, Sum.elim_inr, ite_true] using
    ((rot_inner hs hs' true false).trans (by simp : (if true = false then (1 : ℝ) else 0) = 0))

/-- A point of the empty positive assignment forces exactly the planted conditions. -/
theorem forced_empty (e : D.edges) (h : Register X Y) (b : Bool) :
    (D.positive e).forced (D.emptyPos e).1.1 h b ↔ D.req e.1.1 e.1.2.1 h b := by
  simp [Rule.forced, emptyPos, positive]

def overlap (r s : ℝ) (e : D.edges) (h : Register X Y) : ℝ :=
  ∑ b, (D.positive e).hidden (bias r s) (D.emptyPos e) h b * rot (bias r s h) false b

theorem overlap_forced {e : D.edges} {h : Register X Y} {b : Bool}
    (he : D.req e.1.1 e.1.2.1 h b) (r s : ℝ) :
    D.overlap r s e h = rot (bias r s h) false b := by
  have hf := (D.forced_empty e h b).mpr he
  simp [overlap, (D.positive e).hidden_forced (bias r s) hf]

theorem overlap_free {e : D.edges} {h : Register X Y}
    (he : ∀ b, ¬ D.req e.1.1 e.1.2.1 h b)
    {r s : ℝ} (hl : 0 ≤ bias r s h) (hu : bias r s h ≤ 1) : D.overlap r s e h = 1 := by
  have hf : ¬ ∃ b, (D.positive e).forced (D.emptyPos e).1.1 h b :=
    fun ⟨b,hb⟩ => he b ((D.forced_empty e h b).mp hb)
  simp only [overlap, (D.positive e).hidden_free (bias r s) hf]
  exact (rot_inner hl hu false false).trans (by simp)

theorem overlap_terminal {d : ℕ} (hd : ∀ a, (D.last a).card = d)
    {r s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    ∏ y : Path X × Y, D.overlap r s e (.inr y) = √(1 - s) ^ d := by
  let T : Y ↪ Path X × Y := ⟨Prod.mk e.1.2.1, fun _ _ h => congrArg Prod.snd h⟩
  rw [← prod_subset (subset_univ ((D.last e.1.1).map T)) (f := fun y => D.overlap r s e (.inr y)),
    prod_map, ← hd e.1.1, ← prod_const]
  · refine prod_congr rfl fun g hg => ?_
    exact D.overlap_forced (h := .inr (T g)) (b := false) ⟨rfl,hg,rfl⟩ r s
  · intro y _ hy
    refine D.overlap_free ?_ ?_ ?_ <;> [skip; exact hs; exact hs']
    rintro b ⟨he,hm,-⟩
    exact hy (mem_map.mpr ⟨y.2,hm,Prod.ext he.symm rfl⟩)

theorem overlap_level {z : ℕ} (hz : ∀ i a, (D.pick i a).card = z)
    {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (e : D.edges) (i : Fin k) :
    ∏ w : Prefix X i × X i, D.overlap r s e (.inl ⟨i,w⟩) = √r * √(1 - r) ^ (z - 1) := by
  let T : X i ↪ Prefix X i × X i :=
    ⟨Prod.mk (pathPrefix e.1.2.1 i), fun _ _ h => congrArg Prod.snd h⟩
  have ht := (D.edge_hit e).1 i
  rw [← prod_subset (subset_univ ((D.pick i e.1.1).map T))
      (f := fun w => D.overlap r s e (.inl ⟨i,w⟩)), prod_map]
  · rw [← mul_prod_erase _ _ ht]
    congr 1
    · exact D.overlap_forced (h := .inl ⟨i,T (e.1.2.1 i)⟩) (b := true)
        ⟨rfl,ht,by simp⟩ r s
    · rw [← hz i e.1.1, ← card_erase_of_mem ht, ← prod_const]
      refine prod_congr rfl fun g hg => ?_
      obtain ⟨hne,hp⟩ := mem_erase.mp hg
      exact D.overlap_forced (h := .inl ⟨i,T g⟩) (b := false) ⟨rfl,hp,by simp [hne]⟩ r s
  · intro w _ hw
    refine D.overlap_free ?_ ?_ ?_ <;> [skip; exact hr; exact hr']
    rintro b ⟨he,hm,-⟩
    exact hw (mem_map.mpr ⟨w.2,hm,Prod.ext he.symm rfl⟩)

theorem plant_empty {z d : ℕ} (h : D.Regular z d)
    {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    ((D.plant p r s e)ᵀ * prodMat (defaultFactor (A := A) (X := X) (Y := Y) p r s))
      (D.emptyPos e) () =
      vacuum p r s z k d := by
  rw [plant, prodMat_inner, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have ha : ∏ a : A, ∑ b, D.plantFactor p r s e (D.emptyPos e) (.inl a) b *
      defaultFactor (A := A) (X := X) (Y := Y) p r s () (.inl a) b = √p := by
    rw [prod_eq_single e.1.1]
    · simp [plantFactor, defaultFactor, rot]
    · intro a _ ha
      simp only [plantFactor, defaultFactor, Sum.elim_inl, ite_eq_right ha, emptyPos,
        Option.isSome_none, rot_inner hp hp', ite_true]
    · simp
  rw [ha]
  change √p * ((∏ g : Node X, D.overlap r s e (.inl g)) *
    ∏ y, D.overlap r s e (.inr y)) = _
  rw [Fintype.prod_sigma, D.overlap_terminal h.2 hs hs' e]
  simp_rw [D.overlap_level h.1 hr hr' e]
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul, Nat.mul_comm _ k,
    vacuum]
  ring

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
