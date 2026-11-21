import QuantumQueryProblems.MinimumCut.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# A dense switch family for minimum cuts with two fixed terminals

The ordinary vertices are four heavy cliques. For each off-diagonal pair the
input bit chooses a parallel or crossed pair of unit edges; diagonal parallel
pairs are fixed and heavy. The last label is a terminal, attached by heavy
edges to exactly the first `q / 4` vertices of `A`. The other terminal is
label zero (in `X` for positive `q`). This uses the two Hamming layers
`q * W / 8 - 1` and `q * W / 8 + 1` when `8 ∣ q`.

Numbered labels interleave `xᵢ,bᵢ`, then `yⱼ,aⱼ`. The public equivalence
`labelEquiv` separates arguments about blocks from the ordering of the
actual adjacency-array oracle.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset MinimumCut

/-- The four ordinary cliques, in the order used within the two sets of paired labels. -/
inductive Block | X | B | Y | A
  deriving DecidableEq, Repr

instance : Fintype Block where
  elems := ⟨([.X,.B,.Y,.A] : List Block), by decide⟩
  complete P := by cases P <;> decide

/-- There is no input bit on the two fixed heavy diagonal matchings. -/
abbrev OffDiag (q : ℕ) := {p : Fin q × Fin q // p.1 ≠ p.2}

/-- A semantic name for a label: `none` is the extra terminal. -/
abbrev Site (q : ℕ) := Option (Block × Fin q)

/-- Label of a vertex in one of the four cliques. -/
def vtx (q : ℕ) : Block → Fin q → Fin (4 * q + 1)
  | .X, i => ⟨2 * i, by have := i.isLt; omega⟩
  | .B, i => ⟨2 * i + 1, by have := i.isLt; omega⟩
  | .Y, i => ⟨2 * q + 2 * i, by have := i.isLt; omega⟩
  | .A, i => ⟨2 * q + 2 * i + 1, by have := i.isLt; omega⟩

/-- The sink, ordered after the four cliques. -/
def terminal (q : ℕ) : Fin (4 * q + 1) := Fin.last (4 * q)

/-- The source, the first vertex of `X` when the block size is positive. -/
def source (q : ℕ) : Fin (4 * q + 1) := 0

@[simp] theorem source_eq_vtx {q : ℕ} (hq : 0 < q) :
    source q = vtx q .X ⟨0, hq⟩ := rfl

theorem source_ne_terminal {q : ℕ} (hq : 0 < q) : source q ≠ terminal q := by
  intro h
  have := congrArg Fin.val h
  simp [source, terminal] at this
  omega

/-- Code and decode between semantic sites and the interleaved integers. -/
def label {q : ℕ} : Site q → Fin (4 * q + 1)
  | none => terminal q
  | some (P, i) => vtx q P i

def decode {q : ℕ} (v : Fin (4 * q + 1)) : Site q :=
  if h : v.val < 2 * q then
    some (if v.val % 2 = 0 then .X else .B, ⟨v.val / 2, by omega⟩)
  else if h' : v.val < 4 * q then
    some (if (v.val - 2 * q) % 2 = 0 then .Y else .A, ⟨(v.val - 2*q)/2, by omega⟩)
  else none

@[simp] theorem decode_terminal (q : ℕ) : decode (terminal q) = none := by
  have hn : ¬ 4*q < 2*q := by omega
  simp [decode,terminal,hn]

@[simp] theorem decode_vtx {q : ℕ} (P : Block) (i : Fin q) :
    decode (vtx q P i) = some (P, i) := by
  have hi := i.isLt
  cases P
  · have h : 2*i.val < 2*q := by omega
    have h' : (2*i.val)%2=0 := by omega
    simp [decode,vtx,h,h']
  · have h : 2*i.val+1 < 2*q := by omega
    have h' : (2*i.val+1)%2≠0 := by omega
    simp only [decode,vtx,h,h',↓reduceDIte,↓reduceIte,Option.some.injEq,
      Prod.mk.injEq,true_and,Fin.ext_iff]
    omega
  · have h : ¬ 2*q+2*i.val < 2*q := by omega
    have h' : 2*q+2*i.val < 4*q := by omega
    simp [decode,vtx,h,h']
  · have h : ¬ 2*q+2*i.val+1 < 2*q := by omega
    have h' : 2*q+2*i.val+1 < 4*q := by omega
    have h'' : (2*q+2*i.val+1-2*q)%2≠0 := by omega
    simp only [decode,vtx,h,h',h'',↓reduceDIte,↓reduceIte,Option.some.injEq,
      Prod.mk.injEq,true_and,Fin.ext_iff]
    omega

@[simp] theorem label_decode {q : ℕ} (v : Fin (4 * q + 1)) : label (decode v) = v := by
  have hv := v.isLt
  unfold decode
  split_ifs <;> apply Fin.ext <;> simp_all [label, vtx, terminal] <;> omega

/-- Public equivalence for reindexing sums and finite sets over the physical labels. -/
def labelEquiv (q : ℕ) : Site q ≃ Fin (4*q+1) where
  toFun := label
  invFun := decode
  left_inv := by
    rintro (_ | ⟨P,i⟩)
    · exact decode_terminal q
    · exact decode_vtx P i
  right_inv := label_decode

@[simp] theorem labelEquiv_none (q : ℕ) : labelEquiv q none = terminal q := rfl
@[simp] theorem labelEquiv_some {q : ℕ} (P : Block) (i : Fin q) :
    labelEquiv q (some (P,i)) = vtx q P i := rfl

@[simp] theorem vtx_inj {q : ℕ} {P Q : Block} {i j : Fin q} :
    vtx q P i = vtx q Q j ↔ P = Q ∧ i = j := by
  change labelEquiv q (some (P,i)) = labelEquiv q (some (Q,j)) ↔ _
  rw [(labelEquiv q).injective.eq_iff, Option.some.injEq, Prod.mk.injEq]

@[simp] theorem vtx_ne_terminal {q : ℕ} (P : Block) (i : Fin q) :
    vtx q P i ≠ terminal q := by
  intro h
  simpa using congrArg decode h

variable {q : ℕ}

/-- Extend the bit matrix by a public false diagonal. -/
def switchBit (z : OffDiag q → Bool) (i j : Fin q) : Bool :=
  if h : i ≠ j then z ⟨(i,j),h⟩ else false

@[simp] theorem switchBit_diag (z : OffDiag q → Bool) (i : Fin q) :
    switchBit z i i = false := by simp [switchBit]

theorem switchBit_off (z : OffDiag q → Bool) {i j : Fin q} (h : i ≠ j) :
    switchBit z i j = z ⟨(i,j),h⟩ := by simp [switchBit,h]

/-- Weights on the two unflipped and the two flipped pairs, respectively. -/
def straightW (W : ℕ) (z : OffDiag q → Bool) (i j : Fin q) : ℚ :=
  if i = j then W else if switchBit z i j then 0 else 1

def crossW (z : OffDiag q → Bool) (i j : Fin q) : ℚ :=
  if switchBit z i j then 1 else 0

/-- Internal degree contribution inside a clique and the terminal attachment. -/
def cliqueW (W : ℕ) (i j : Fin q) : ℚ := if i = j then 0 else W

def attachW (q W : ℕ) (P : Block) (i : Fin q) : ℚ :=
  if P = .A ∧ i.val < q/4 then W else 0

/-- Symmetric weight table on core blocks (the bit is always indexed by the
left-pair coordinate first even in the transposed row). -/
def coreW (W : ℕ) (z : OffDiag q → Bool) : Block → Fin q → Block → Fin q → ℚ
  | .X,i,.X,j | .B,i,.B,j | .Y,i,.Y,j | .A,i,.A,j => cliqueW W i j
  | .X,i,.Y,j | .Y,j,.X,i | .B,i,.A,j | .A,j,.B,i => straightW W z i j
  | .X,i,.A,j | .A,j,.X,i | .B,i,.Y,j | .Y,j,.B,i => crossW z i j
  | _,_,_,_ => 0

def siteW (W : ℕ) (z : OffDiag q → Bool) : Site q → Site q → ℚ
  | none,none => 0
  | none,some (P,i) | some (P,i),none => attachW q W P i
  | some (P,i),some (Q,j) => coreW W z P i Q j

theorem coreW_symm (W : ℕ) (z : OffDiag q → Bool) (P Q : Block) (i j : Fin q) :
    coreW W z P i Q j = coreW W z Q j P i := by
  cases P <;> cases Q <;> simp [coreW,cliqueW,eq_comm]

theorem siteW_symm (W : ℕ) (z : OffDiag q → Bool) (u v : Site q) :
    siteW W z u v = siteW W z v u := by
  rcases u with _ | ⟨P,i⟩ <;> rcases v with _ | ⟨Q,j⟩ <;>
    first | rfl | exact coreW_symm _ _ _ _ _ _

theorem siteW_loopless (W : ℕ) (z : OffDiag q → Bool) (v : Site q) :
    siteW W z v v = 0 := by
  rcases v with _ | ⟨P,i⟩
  · rfl
  · cases P <;> simp [siteW,coreW,cliqueW]

theorem siteW_mem (W : ℕ) (z : OffDiag q → Bool) (u v : Site q) :
    siteW W z u v = 0 ∨ siteW W z u v = 1 ∨ siteW W z u v = W := by
  rcases u with _ | ⟨P,i⟩ <;> rcases v with _ | ⟨Q,j⟩
  · exact Or.inl rfl
  · simp only [siteW,attachW]; split_ifs <;> simp
  · simp only [siteW,attachW]; split_ifs <;> simp
  · cases P <;> cases Q <;> simp only [siteW,coreW,cliqueW,straightW,crossW] <;>
      (try split_ifs) <;> simp

/-- The dense, four-clique weighted graph with both terminals fixed. -/
def hardGraph (q W : ℕ) (z : OffDiag q → Bool) : WGraph (Fin (4*q+1)) where
  w u v := siteW W z (decode u) (decode v)
  symm u v := siteW_symm W z _ _
  loopless v := siteW_loopless W z _
  nonneg u v := by rcases siteW_mem W z (decode u) (decode v) with h | h | h <;> rw [h] <;> simp

/-- All positive weights are either `1` or `W`. -/
theorem hardGraph_w_mem (W : ℕ) (z : OffDiag q → Bool) (u v : Fin (4 * q + 1)) :
    (hardGraph q W z).w u v = 0 ∨ (hardGraph q W z).w u v = 1 ∨
    (hardGraph q W z).w u v = W := siteW_mem W z _ _

@[simp] theorem hardGraph_w_vtx (W : ℕ) (z : OffDiag q → Bool) (P Q : Block) (i j : Fin q) :
    (hardGraph q W z).w (vtx q P i) (vtx q Q j) = coreW W z P i Q j := by
  simp [hardGraph,siteW]

@[simp] theorem hardGraph_w_terminal (W : ℕ) (z : OffDiag q → Bool) (P : Block) (i : Fin q) :
    (hardGraph q W z).w (terminal q) (vtx q P i) = attachW q W P i := by
  simp [hardGraph,siteW]

@[simp] theorem hardGraph_w_to_terminal (W : ℕ) (z : OffDiag q → Bool) (P : Block) (i : Fin q) :
    (hardGraph q W z).w (vtx q P i) (terminal q) = attachW q W P i := by
  simp [hardGraph,siteW]


/-- Sum over the four blocks in the same order as the vertex labels. -/
theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : Block → R) :
    ∑ P, f P = f .X + f .B + f .Y + f .A := by
  change (Multiset.map f ↑[Block.X, .B, .Y, .A]).sum = _
  simp [add_assoc]

/-- Explicit reindexing of a sum over all physical vertices. -/
theorem sum_vertices {R : Type*} [AddCommMonoid R] (f : Fin (4 * q + 1) → R) :
    ∑ v, f v = f (terminal q) +
      ∑ j, (f (vtx q .X j) + f (vtx q .B j) + f (vtx q .Y j) + f (vtx q .A j)) := by
  rw [← (labelEquiv q).sum_comp f, Fintype.sum_option, Fintype.sum_prod_type_right]
  simp only [labelEquiv_none,labelEquiv_some,sum_blocks]

/-- At index `j` the four weights in a core row are, as a multiset,
`W,1,0,0` off the diagonal and `W,0,0,0` on the diagonal. -/
theorem core_row_observable {R : Type*} [AddCommMonoid R] (f : ℚ → R)
    (W : ℕ) (z : OffDiag q → Bool) (P : Block) (i j : Fin q) :
    f (coreW W z P i .X j) + f (coreW W z P i .B j) +
    f (coreW W z P i .Y j) + f (coreW W z P i .A j) =
    f W + (if i=j then f 0 else f 1) + f 0 + f 0 := by
  by_cases hij : i = j
  · subst j
    cases P <;> simp [coreW,cliqueW,straightW,crossW] <;> ac_rfl
  · have hji := Ne.symm hij
    cases hb : switchBit z i j <;> cases hb' : switchBit z j i <;>
      cases P <;> simp [coreW,cliqueW,straightW,crossW,hij,hji,hb,hb'] <;> ac_rfl

/-- The whole multiset of incident weights (including absences) is public in every row. -/
theorem row_observable_eq {R : Type*} [AddCommMonoid R] (f : ℚ → R)
    (W : ℕ) (z z' : OffDiag q → Bool) (v : Fin (4 * q + 1)) :
    (∑ u, f ((hardGraph q W z).w v u)) = ∑ u, f ((hardGraph q W z').w v u) := by
  obtain ⟨v,rfl⟩ := (labelEquiv q).surjective v
  rcases v with _ | ⟨P,i⟩
  · simp [sum_vertices,hardGraph_w_terminal,(hardGraph q W z).loopless,
      (hardGraph q W z').loopless]
  · simp only [labelEquiv_some, sum_vertices, hardGraph_w_vtx, hardGraph_w_to_terminal,
      core_row_observable]

/-- Public ordinary degrees, even without the heavy-edge positivity promise. -/
theorem deg_hardGraph_eq (W : ℕ) (z z' : OffDiag q → Bool) (v : Fin (4 * q + 1)) :
    (hardGraph q W z).deg v = (hardGraph q W z').deg v := by
  unfold WGraph.deg WGraph.nbrs
  simp only [card_filter]
  exact row_observable_eq (fun a => if 0<a then 1 else 0) W z z' v

/-- Public weighted degrees as well as public ordinary degrees. -/
theorem weightedDegree_hardGraph_eq (W : ℕ) (z z' : OffDiag q → Bool) (v : Fin (4 * q + 1)) :
    (∑ u, (hardGraph q W z).w v u) = ∑ u, (hardGraph q W z').w v u :=
  row_observable_eq id W z z' v

/-- The degree calculation at a nonterminal; here `F` can read any statistic of a weight. -/
theorem row_observable_vtx {R : Type*} [AddCommMonoid R] (f : ℚ → R) (W : ℕ)
    (z : OffDiag q → Bool) (P : Block) (i : Fin q) :
    (∑ u, f ((hardGraph q W z).w (vtx q P i) u)) =
    f (attachW q W P i) +
      ∑ j, (f W + (if i=j then f 0 else f 1) + f 0 + f 0) := by
  rw [sum_vertices]
  simp only [hardGraph_w_vtx, hardGraph_w_to_terminal,core_row_observable]

/-- Exactly the first `q / 4` terminal slots are occupied. -/
theorem sum_terminal_prefix {R : Type*} [AddCommMonoid R] (c : R) :
    (∑ i : Fin q, if i.val < q/4 then c else 0) = (q/4) • c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < q/4 then c else 0), sum_ite]
  have hf : (range q).filter (fun i => i < q/4) = range (q/4) := by
    ext i; simp only [mem_filter,mem_range]; omega
  simp [hf]

/-- Total weight incident to `t`: the comparison threshold on the two Hamming layers. -/
theorem weightedDegree_terminal (W : ℕ) (z : OffDiag q → Bool) :
    (∑ u, (hardGraph q W z).w (terminal q) u) = (q/4 : ℕ) * (W : ℚ) := by
  rw [sum_vertices]
  simp [hardGraph_w_terminal, (hardGraph q W z).loopless,attachW,sum_terminal_prefix]
/-- There is exactly one excluded diagonal coordinate per index. -/
private def diagEquiv (q : ℕ) :
    Fin q ≃ {p : Fin q × Fin q // p.1 = p.2} where
  toFun i := ⟨(i,i),rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨i,j⟩,h⟩; change i=j at h; subst j; rfl

/-- Number of independent hidden bits. -/
theorem card_OffDiag (q : ℕ) : Fintype.card (OffDiag q) = q * (q - 1) := by
  unfold OffDiag
  rw [Fintype.card_subtype_compl (fun p : Fin q × Fin q => p.1 = p.2),
    ← Fintype.card_congr (diagEquiv q)]
  simp [Nat.mul_sub]

/-- Hamming layer halfway through the two possible layer weights. -/
abbrev countingLevel (q W : ℕ) := (q / 8) * W

/-- Conditions on the Hamming promise needed by the counting lower bound. -/
theorem countingParams {q W : ℕ} (hq : 8 ≤ q) (hW : 1 ≤ W) (hWq : W ≤ q) :
    1 ≤ countingLevel q W ∧ 2 * countingLevel q W + 1 ≤ Fintype.card (OffDiag q) := by
  have hb : 1 ≤ q/8 := by omega
  constructor
  · exact Nat.mul_le_mul hb hW
  · rw [card_OffDiag]
    have hstep := Nat.mul_le_mul (show 2*(q/8) ≤ q-2 by omega) hWq
    have hnext : q-1 = (q-2)+1 := by omega
    rw [hnext, Nat.mul_add, Nat.mul_one, Nat.mul_comm q (q-2)]
    unfold countingLevel
    rw [← Nat.mul_assoc]
    omega

/-- Quantitative scale on the eight-divisible grid, with the constant of Theorem 27. -/
theorem countingScale {q W : ℕ} (hq : 8 ≤ q) (hdiv : 8 ∣ q) :
    (q:ℝ) * Real.sqrt ((q:ℝ)*W) / 408 ≤
    Real.sqrt ((Fintype.card (OffDiag q):ℝ) * countingLevel q W) / 102 := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hq0 : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hqw : 0 ≤ (q:ℝ)*W := by positivity
  have hdiv' : ((q/8 : ℕ) : ℝ)*8 = (q:ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hlevel : (countingLevel q W : ℝ) = (q:ℝ)*W/8 := by
    simp only [countingLevel, Nat.cast_mul]
    rw [← hdiv']
    ring
  have hcard : (Fintype.card (OffDiag q) : ℝ) = (q:ℝ)*((q:ℝ)-1) := by
    rw [card_OffDiag, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
  have hn : (q:ℝ)^2 ≤ 2 * (Fintype.card (OffDiag q):ℝ) := by
    rw [hcard]
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq2)]
  have hsq : (q:ℝ)^2*((q:ℝ)*W) ≤ 16*((Fintype.card (OffDiag q):ℝ)*countingLevel q W) := by
    rw [hlevel]
    linarith only [mul_le_mul_of_nonneg_right hn hqw]
  have hh := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0, Real.sqrt_mul (by norm_num : (0:ℝ)≤16)] at hh
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  rw [h16] at hh
  linarith only [hh]
end QuantumQueryProblems.MinimumSTCut.Lower
