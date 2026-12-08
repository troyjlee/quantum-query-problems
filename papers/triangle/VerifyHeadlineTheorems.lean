import QuantumQueryProblems.Triangle.Lower.Theorem51
import QuantumQueryProblems.Triangle.Lower.Main
import QuantumQueryProblems.Triangle.Lower.Detection
import QuantumQueryProblems.Triangle.Upper.Main
import QuantumQueryProblems.Triangle.Upper.PlainEndpoints
import QuantumQueryProblems.Triangle.Lower.PlainEndpoints
import QuantumQueryProblems.Triangle.Lower.Corollary12

/-! # Triangle finding: checking the headline theorem statements

Each `check_…` theorem below restates, word for word, a theorem that `README.md` in this folder
shows or cites by name, and proves it by citing the formalization in
`QuantumQueryProblems/Triangle`. If this file compiles, the formalization proves exactly these
statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, the phase/XOR bridge, what the triangle predicates and the
planted distribution say, that the hypotheses of Theorem 5.1 can be met, the paper's form of the
upper bound in the standard model, the two bounds on the least number of queries for finding
(with the value oracle and with the XOR oracle), what `⊑` means in Corollary 1.2, that its
hypotheses can be met and the paper's form of its bound, and the numbers the page gives about the
constants. The `example`s are the page's examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/triangle/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace TriangleHeadlineVerification

/-! ## The library's model: unfolded definitions -/

section Model

open QuantumQueryComplexity
open scoped Matrix

variable {ι O W : Type}

/-- The XOR oracle on a query index: XOR the bit `a i` into the answer register. -/
theorem xorOracleMap_some (a : ι → Bool) (i : ι) (t : Option Bool) (w : W) :
    xorOracleMap a ((some i, t, w) : QBasis ι Bool W) = (some i, optXor t (some (a i)), w) :=
  rfl

/-- info: 'TriangleHeadlineVerification.xorOracleMap_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.xorOracleMap_some

/-- The XOR oracle does nothing when no query is made. -/
theorem xorOracleMap_none (a : ι → Bool) (t : Option Bool) (w : W) :
    xorOracleMap a ((none, t, w) : QBasis ι Bool W) = (none, t, w) :=
  rfl

/-- info: 'TriangleHeadlineVerification.xorOracleMap_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.xorOracleMap_none

/-- `optXor` XORs a bit into an answer bit; a blank answer stays blank. -/
theorem optXor_cases (b c : Bool) :
    optXor (some b) (some c) = some (xor b c) ∧ optXor none (some c) = none :=
  ⟨rfl, rfl⟩

/-- info: 'TriangleHeadlineVerification.optXor_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.optXor_cases

/-- The state after `t + 1` XOR queries: a query, then the next input-independent unitary. -/
theorem xorState_succ_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (A : QAlg ι Bool O W) (a : ι → Bool) (t : ℕ) :
    xorState A a (t + 1) = A.step (t + 1) *ᵥ (xorOracleMat a *ᵥ xorState A a t) :=
  rfl

/-- info: 'TriangleHeadlineVerification.xorState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xorState_succ_unfold

/-- An XOR query is the permutation matrix of `xorOracleMap`. -/
theorem xorOracleMat_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (a : ι → Bool) :
    xorOracleMat (W := W) a = qPerm (xorOraclePerm a) :=
  rfl

/-- info: 'TriangleHeadlineVerification.xorOracleMat_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xorOracleMat_unfold

/-- Success with XOR queries: the mass of the final state on outputs that are valid for the
input. -/
theorem xorSuccessProbOn_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {X : Type} (A : QAlg ι Bool O W) (q : ℕ) (read : X → ι → Bool)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    xorSuccessProbOn A q read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (xorState A (read x) q h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'TriangleHeadlineVerification.xorSuccessProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xorSuccessProbOn_unfold

/-- The XOR query complexity: the least budget at which some algorithm on some finite workspace
computes `f` with error at most `ε` on every input. -/
theorem xorQQueryOn_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {X : Type} [DecidableEq O] (read : X → ι → Bool) (f : X → O)
    (ε : ℝ) :
    xorQQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι Bool O W),
          ∀ x : X, 1 - ε ≤ qProb A.readout (xorState A (read x) q) (f x)} :=
  rfl

/-- info: 'TriangleHeadlineVerification.xorQQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xorQQueryOn_unfold

/-- The phase oracle of [CGZ] (3.1): the phase `(−1)^{aᵢ}` on `(some i, some true, w)`. -/
theorem phaseSign_some_true (a : ι → Bool) (i : ι) (w : W) :
    phaseSign a ((some i, some true, w) : QBasis ι Bool W) = if a i then -1 else 1 :=
  rfl

/-- info: 'TriangleHeadlineVerification.phaseSign_some_true' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.phaseSign_some_true

/-- The XOR oracle is the phase oracle conjugated by a Hadamard gate on the answer bit. -/
theorem xor_is_hadamard_phase [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (a : ι → Bool) :
    xorOracleMat (W := W) a = hadAns * phaseOracleMat a * hadAns :=
  xorOracleMat_eq_hadAns_phase a

/-- info: 'TriangleHeadlineVerification.xor_is_hadamard_phase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xor_is_hadamard_phase

/-- The average success under a distribution `ρ` on labelled inputs. -/
theorem avgXorSuccessProb_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {Ω : Type} [Fintype Ω] (ρ : FinDist Ω) (A : QAlg ι Bool O W)
    (q : ℕ) (read : Ω → ι → Bool) (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] :
    ρ.avgXorSuccessProb A q read Good = ∑ ω, ρ.mass ω * xorSuccessProbOn A q read Good ω :=
  rfl

/-- info: 'TriangleHeadlineVerification.avgXorSuccessProb_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.avgXorSuccessProb_unfold

variable {σ : Type}

/-- The value oracle on a query index: swap a blank answer with the answer `a i`. -/
theorem oracleMap_some [DecidableEq σ] (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a ((some i, t, w) : QBasis ι σ W) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'TriangleHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.oracleMap_some

/-- The state after `t + 1` value queries. -/
theorem state_succ_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype σ] [DecidableEq σ] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'TriangleHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.state_succ_unfold

/-- Success with value queries. -/
theorem successProbOn_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype σ] [DecidableEq σ] {X : Type} (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    successProbOn A q read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (A.state (read x) q h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'TriangleHeadlineVerification.successProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.successProbOn_unfold

end Model

/-! ## The standard XOR model -/

section PlainModel

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped Matrix

variable {ι O W : Type}

/-- The standard oracle `|i, b, w⟩ ↦ |i, b ⊕ a i, w⟩`. -/
theorem plainOracleMap_unfold (a : ι → Bool) (i : ι) (b : Bool) (w : W) :
    plainOracleMap a ((i, b, w) : PBasis ι W) = (i, xor b (a i), w) :=
  rfl

/-- info: 'TriangleHeadlineVerification.plainOracleMap_unfold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.plainOracleMap_unfold

/-- The state after `t + 1` standard queries. -/
theorem plainState_succ_unfold [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (A : PAlg ι O W) (a : ι → Bool) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (plainOracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'TriangleHeadlineVerification.plainState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.plainState_succ_unfold

end PlainModel

/-! ## Graphs, adjacency bits and outputs -/

section Graphs

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower

variable {N : ℕ}

/-- The bit of a pair `s(u, v)` is `true` exactly when `uv` is an edge. -/
theorem adjRead_mk (G : SimpleGraph (Fin N)) (u v : Fin N) :
    adjRead G s(u, v) = true ↔ G.Adj u v := by
  simp [adjRead]

/-- info: 'TriangleHeadlineVerification.adjRead_mk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.adjRead_mk

/-- A diagonal pair reads `false`. -/
theorem adjRead_diag (G : SimpleGraph (Fin N)) (v : Fin N) : adjRead G s(v, v) = false := by
  simp [adjRead]

/-- info: 'TriangleHeadlineVerification.adjRead_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.adjRead_diag

/-- `¬ G.CliqueFree 3` says that `G` has three pairwise adjacent vertices. -/
theorem has_triangle_iff (G : SimpleGraph (Fin N)) :
    ¬ G.CliqueFree 3 ↔ ∃ a b c : Fin N, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.is3Clique_iff]
  constructor
  · rintro ⟨_, a, b, c, hab, hac, hbc, -⟩
    exact ⟨a, b, c, hab, hbc, hac⟩
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    exact ⟨{a, b, c}, a, b, c, hab, hac, hbc, rfl⟩

/-- info: 'TriangleHeadlineVerification.has_triangle_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.has_triangle_iff

/-- A graph has a triangle exactly when some output is valid for it. -/
theorem has_triangle_iff_exists_out (G : SimpleGraph (Fin N)) :
    ¬ G.CliqueFree 3 ↔ ∃ o, IsTriangleOut G o := by
  rw [has_triangle_iff]
  exact ⟨fun ⟨a, b, c, h⟩ => ⟨(a, b, c), h⟩, fun ⟨o, h⟩ => ⟨o.1, o.2.1, o.2.2, h⟩⟩

/-- info: 'TriangleHeadlineVerification.has_triangle_iff_exists_out' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.has_triangle_iff_exists_out

/-- The three vertices of `K₃`, in any order, are a valid output; a repeated vertex is not. -/
example : IsTriangleOut (⊤ : SimpleGraph (Fin 3)) (2, 0, 1) := by simp [IsTriangleOut]

example : ¬ IsTriangleOut (⊤ : SimpleGraph (Fin 3)) (0, 0, 1) := by simp [IsTriangleOut]

/-- On `K₃` the correct detection output is `true`; on the empty graph it is `false`. -/
example : IsDetectOut (⊤ : SimpleGraph (Fin 3)) true := by
  simpa [IsDetectOut] using (has_triangle_iff ⊤).mpr ⟨0, 1, 2, by decide, by decide, by decide⟩

example : IsDetectOut (⊥ : SimpleGraph (Fin 3)) false := by simp [IsDetectOut]

end Graphs

/-! ## Theorem 1.1 of [CGZ]: triangle finding -/

section Theorem11

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower

variable {N : ℕ}

theorem check_theorem_1_1 (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t :=
  QuantumQueryProblems.Triangle.Lower.theorem_1_1 hN A t hA

/-- info: 'TriangleHeadlineVerification.check_theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.check_theorem_1_1

theorem check_theorem_1_1_std (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ successProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 100000 ≤ t :=
  QuantumQueryProblems.Triangle.Lower.theorem_1_1_std hN A t hA

/-- info: 'TriangleHeadlineVerification.check_theorem_1_1_std' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_theorem_1_1_std

/-- **The size of the constant.** For every `N ≤ 50000¹²` the bound `N^{13/12}/50000` is at most
`N`. -/
theorem finding_bound_at_most_linear (hN : N ≤ 50000 ^ 12) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hpos
  have hnR : (N : ℝ) ≤ 50000 ^ 12 := by exact_mod_cast hN
  have h12 : (N : ℝ) ^ ((1 : ℝ) / 12) ≤ 50000 := by
    calc (N : ℝ) ^ ((1 : ℝ) / 12) ≤ ((50000 : ℝ) ^ 12) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow hn0.le hnR (by norm_num)
      _ = 50000 := by
          rw [← Real.rpow_natCast (50000 : ℝ) 12, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsplit : (N : ℝ) ^ ((13 : ℝ) / 12) = N * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [show (13 : ℝ) / 12 = 1 + 1 / 12 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  rw [hsplit, div_le_iff₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left h12 hn0.le

/-- info: 'TriangleHeadlineVerification.finding_bound_at_most_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.finding_bound_at_most_linear

end Theorem11

/-! ## Theorem 5.1 of [CGZ]: planted triangles in a host graph -/

section Theorem51

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem check_theorem_5_1 [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  QuantumQueryProblems.Triangle.Lower.theorem_5_1 G q hp hlog A t

/-- info: 'TriangleHeadlineVerification.check_theorem_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.check_theorem_5_1

theorem check_theorem_5_1_std [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * (2 * (t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  QuantumQueryProblems.Triangle.Lower.theorem_5_1_std G q hp hlog A t

/-- info: 'TriangleHeadlineVerification.check_theorem_5_1_std' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_theorem_5_1_std

/-- `ν = Bernoulli(p)^{⊗I}`: each host edge is present with probability `p`, independently. -/
theorem prior_mass (q : Density) (x : Coord G → Bool) :
    (prior G q).mass x = ∏ i, if x i then q.p else 1 - q.p :=
  rfl

/-- info: 'TriangleHeadlineVerification.prior_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.prior_mass

/-- `μ_T` is `ν` conditioned on "`T` is the unique candidate present". -/
theorem posDist_mass_unfold (q : Density) (T : Tri G) (y : Coord G → Bool) :
    (posDist G q T).mass y
      = if UniqueTri G T y then (prior G q).mass y / (prior G q).probOf (UniqueTri G T) else 0 :=
  rfl

/-- info: 'TriangleHeadlineVerification.posDist_mass_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.posDist_mass_unfold

/-- `μ⁺` draws the label `T` uniformly from the `M` candidates and then `y ∼ μ_T`. -/
theorem posMix_mass [Nonempty (Tri G)] (q : Density) (T : Tri G) (y : Coord G → Bool) :
    (posMix G q).mass (T, y) = 1 / (Fintype.card (Tri G) : ℝ) * (posDist G q T).mass y :=
  rfl

/-- info: 'TriangleHeadlineVerification.posMix_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.posMix_mass

/-- On an input whose unique present candidate is `T`, a valid output is a listing of the three
vertices of `T`. -/
theorem triOut_iff_of_uniqueTri {T : Tri G} {y : Coord G → Bool} (hy : UniqueTri G T y)
    (o : V × V × V) : TriOut G y o ↔ T.1 = {o.1, o.2.1, o.2.2} := by
  constructor
  · rintro ⟨T', hP, hT'⟩
    rw [← (hy T').mp hP]
    exact hT'
  · intro h
    exact ⟨T, (hy T).mpr rfl, h⟩

/-- info: 'TriangleHeadlineVerification.triOut_iff_of_uniqueTri' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.triOut_iff_of_uniqueTri

/-- **`Density` restricts nothing.** On a host graph with a triangle, every `p` allowed by the
first condition of (5.1) satisfies `p ≤ 1/2`. -/
theorem le_half_of_hp [Nonempty (Tri G)] {p : ℝ}
    (hp : p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ))) : p ≤ 1 / 2 := by
  obtain ⟨⟨T, hT⟩⟩ := ‹Nonempty (Tri G)›
  obtain ⟨a, b, c, hab, -, -, -⟩ :=
    SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)
  have h1 : 1 ≤ G.maxDegree :=
    ((G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩).trans_le (G.degree_le_maxDegree a)
  have h1' : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast h1
  have hs : 1 ≤ Real.sqrt (G.maxDegree : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h1'
  have h10 : 1 / (10 * Real.sqrt (G.maxDegree : ℝ)) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- info: 'TriangleHeadlineVerification.le_half_of_hp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.le_half_of_hp

omit [DecidableEq V] in
/-- **The hypotheses need a large maximum degree**: together they give `log(2m) ≤ √Δ/10`. -/
theorem hyp_forces_large_degree (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p) :
    Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ Real.sqrt (G.maxDegree : ℝ) / 10 := by
  refine hlog.trans ?_
  have hD : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  rcases hD.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hs : 0 < Real.sqrt (G.maxDegree : ℝ) := Real.sqrt_pos.mpr h
    have hsq : Real.sqrt (G.maxDegree : ℝ) * Real.sqrt (G.maxDegree : ℝ) = G.maxDegree :=
      Real.mul_self_sqrt hD
    calc (G.maxDegree : ℝ) * q.p ≤ G.maxDegree * (1 / (10 * Real.sqrt (G.maxDegree : ℝ))) :=
          mul_le_mul_of_nonneg_left hp hD
      _ = Real.sqrt (G.maxDegree : ℝ) / 10 := by
          rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
          nlinarith [hsq]

/-- info: 'TriangleHeadlineVerification.hyp_forces_large_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.hyp_forces_large_degree

/-- **The paper's form of Theorem 5.1**: there are absolute constants `C₀, C₁ > 0` such that
(5.1) gives (5.2). Here `C₀ = 1` and `C₁ = 2200`. -/
theorem theorem_5_1_paper_form :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        [Nonempty (Tri G)] (q : Density),
        q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)) →
        C₀ * Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p →
        ∀ {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ),
          Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2)
              (fun ty o => TriOut G ty.2 o))
            ≤ C₁ * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
                / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) := by
  refine ⟨1, 2200, one_pos, by norm_num, ?_⟩
  intro V _ _ G _ _ q hp hlog W _ _ A t
  exact QuantumQueryProblems.Triangle.Lower.theorem_5_1 G q hp (by simpa using hlog) A t

/-- info: 'TriangleHeadlineVerification.theorem_5_1_paper_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.theorem_5_1_paper_form

theorem check_tripDensity_hyp {n : ℕ} (hn : 100000000 ≤ n) :
    (tripDensity n (by omega)).p ≤ 1 / (10 * Real.sqrt ((tripartite n).maxDegree : ℝ)) ∧
      Real.log (2 * ((tripartite n).edgeFinset.card : ℝ))
        ≤ (tripartite n).maxDegree * (tripDensity n (by omega)).p :=
  QuantumQueryProblems.Triangle.Lower.tripDensity_hyp hn

/-- info: 'TriangleHeadlineVerification.check_tripDensity_hyp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_tripDensity_hyp

/-- The density used for `K_{n,n,n}`: `p = 1/(10√(2n))`. -/
theorem tripDensity_p {n : ℕ} (hn : 0 < n) :
    (tripDensity n hn).p = 1 / (10 * Real.sqrt (2 * n)) :=
  rfl

/-- info: 'TriangleHeadlineVerification.tripDensity_p' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.tripDensity_p

theorem check_nonempty_tri_tripartite {n : ℕ} (hn : 0 < n) : Nonempty (Tri (tripartite n)) :=
  QuantumQueryProblems.Triangle.Lower.nonempty_tri_tripartite hn

/-- info: 'TriangleHeadlineVerification.check_nonempty_tri_tripartite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_nonempty_tri_tripartite

end Theorem51

/-! ## The planted distribution is the paper's -/

section Planted

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density)

theorem check_posDist_mass (T : Tri G) (y : Coord G → Bool) :
    (posDist G q T).mass y
      = if UniqueTri G T y then
          (∏ i ∈ (triEdges G T)ᶜ, if y i then q.p else 1 - q.p) / ZT G q T
        else 0 :=
  QuantumQueryProblems.Triangle.Lower.posDist_mass G q T y

/-- info: 'TriangleHeadlineVerification.check_posDist_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_posDist_mass

theorem check_uniqueTri_iff (T : Tri G) (y : Coord G → Bool) :
    UniqueTri G T y ↔ Present G T y ∧ PlantOK G T y :=
  QuantumQueryProblems.Triangle.Lower.uniqueTri_iff G T y

/-- info: 'TriangleHeadlineVerification.check_uniqueTri_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_uniqueTri_iff

end Planted

/-! ## Triangle detection -/

section Detection

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower

theorem check_detection_lower {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  QuantumQueryProblems.Triangle.Lower.detection_lower hN A t hA

/-- info: 'TriangleHeadlineVerification.check_detection_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detection_lower

theorem check_detection_lower_std {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t :=
  QuantumQueryProblems.Triangle.Lower.detection_lower_std hN A t hA

/-- info: 'TriangleHeadlineVerification.check_detection_lower_std' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detection_lower_std

theorem check_detCost_lower {N : ℕ} (hN : 300000000 ≤ N) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ detCost N :=
  QuantumQueryProblems.Triangle.Lower.detCost_lower hN

/-- info: 'TriangleHeadlineVerification.check_detCost_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detCost_lower

/-- **The size of the constant.** For every `N ≤ 10¹⁵` the bound `N^{13/12}/(2·10¹⁶)` is below
`1`. -/
theorem detection_bound_below_one {N : ℕ} (hN : N ≤ 10 ^ 15) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 < 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · norm_num
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hpos
  have hnR : (N : ℝ) ≤ 18 ^ 12 := by
    have : (N : ℝ) ≤ 10 ^ 15 := by exact_mod_cast hN
    linarith [show (10 : ℝ) ^ 15 ≤ 18 ^ 12 by norm_num]
  have h12 : (N : ℝ) ^ ((1 : ℝ) / 12) ≤ 18 := by
    calc (N : ℝ) ^ ((1 : ℝ) / 12) ≤ ((18 : ℝ) ^ 12) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow hn0.le hnR (by norm_num)
      _ = 18 := by
          rw [← Real.rpow_natCast (18 : ℝ) 12, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsplit : (N : ℝ) ^ ((13 : ℝ) / 12) = N * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [show (13 : ℝ) / 12 = 1 + 1 / 12 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  have hN' : (N : ℝ) ≤ 10 ^ 15 := by exact_mod_cast hN
  have hprod : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 12) ≤ 10 ^ 15 * 18 :=
    mul_le_mul hN' h12 (Real.rpow_nonneg hn0.le _) (by norm_num)
  rw [hsplit, div_lt_one (by norm_num)]
  linarith

/-- info: 'TriangleHeadlineVerification.detection_bound_below_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.detection_bound_below_one

/-- **Compared with the linear bound.** For every `N ≤ (2·10¹⁶)¹²` the bound
`N^{13/12}/(2·10¹⁶)` is at most `N`. -/
theorem detection_bound_at_most_linear {N : ℕ} (hN : N ≤ 20000000000000000 ^ 12) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hpos
  have hnR : (N : ℝ) ≤ 20000000000000000 ^ 12 := by exact_mod_cast hN
  have h12 : (N : ℝ) ^ ((1 : ℝ) / 12) ≤ 20000000000000000 := by
    calc (N : ℝ) ^ ((1 : ℝ) / 12) ≤ ((20000000000000000 : ℝ) ^ 12) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow hn0.le hnR (by norm_num)
      _ = 20000000000000000 := by
          rw [← Real.rpow_natCast (20000000000000000 : ℝ) 12, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsplit : (N : ℝ) ^ ((13 : ℝ) / 12) = N * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [show (13 : ℝ) / 12 = 1 + 1 / 12 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  rw [hsplit, div_le_iff₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left h12 hn0.le

/-- info: 'TriangleHeadlineVerification.detection_bound_at_most_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.detection_bound_at_most_linear

theorem check_detCost_le_of_decides {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    detCost N ≤ t :=
  QuantumQueryProblems.Triangle.Lower.detCost_le_of_decides A t hA

/-- info: 'TriangleHeadlineVerification.check_detCost_le_of_decides' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detCost_le_of_decides

theorem check_detCost_mem (m : ℕ) :
    detCost m ∈ XorQueryCounts (id : (Sym2 (Fin m) → Bool) → Sym2 (Fin m) → Bool)
      (triDetect m) (1 / 3) :=
  QuantumQueryProblems.Triangle.Lower.detCost_mem m

/-- info: 'TriangleHeadlineVerification.check_detCost_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.check_detCost_mem

theorem check_triDetect_adjRead {N : ℕ} (G : SimpleGraph (Fin N)) :
    triDetect N (adjRead G) = true ↔ ¬ G.CliqueFree 3 :=
  QuantumQueryProblems.Triangle.Lower.triDetect_adjRead G

/-- info: 'TriangleHeadlineVerification.check_triDetect_adjRead' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_triDetect_adjRead

/-- `graphOf x` has the edge `uv` when `u ≠ v` and the bit of `s(u, v)` is `true`; diagonal bits
are ignored. -/
theorem graphOf_adj {m : ℕ} (x : Sym2 (Fin m) → Bool) (u v : Fin m) :
    (graphOf x).Adj u v ↔ x s(u, v) = true ∧ u ≠ v := by
  simp [graphOf]

/-- info: 'TriangleHeadlineVerification.graphOf_adj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.graphOf_adj

end Detection

/-! ## Theorem 5.1 of [CLM]: the upper bound -/

section Upper

open QuantumQueryComplexity Finset
open QuantumQueryProblems.Triangle.Lower QuantumQueryProblems.Triangle.Upper

theorem check_detection_upper (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W)
      (t : ℕ), (t : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G :=
  QuantumQueryProblems.Triangle.Upper.detection_upper N

/-- info: 'TriangleHeadlineVerification.check_detection_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detection_upper

theorem check_detCost_upper (N : ℕ) :
    (detCost N : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) :=
  QuantumQueryProblems.Triangle.Upper.detCost_upper N

/-- info: 'TriangleHeadlineVerification.check_detCost_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detCost_upper

theorem check_finding_upper {N : ℕ} (hN : 1 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (q : ℕ),
      (q : ℝ) ≤ findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A q adjRead (fun G o => IsTriangleOut G o) G :=
  QuantumQueryProblems.Triangle.Upper.finding_upper hN

/-- info: 'TriangleHeadlineVerification.check_finding_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_finding_upper

/-- The constants: `K_D = 2 · 8192 · 1025` and `K_F = 10¹¹ K_D + 1200`. -/
theorem upper_constants :
    detUpperConst = 2 * 8192 * 1025 ∧ findUpperConst = 1679360000000001200 := by
  refine ⟨by norm_num [detUpperConst], by norm_num [findUpperConst, detUpperConst]⟩

/-- info: 'TriangleHeadlineVerification.upper_constants' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.upper_constants

/-- **The size of the constant.** For every `N ≤ 2³²` the budget `K_D N^{5/4}` is at least the
number `N(N − 1)/2` of pairs of distinct vertices, the cost of reading the whole graph. -/
theorem detection_budget_vs_pairs {N : ℕ} (hN : N ≤ 2 ^ 32) :
    ((N.choose 2 : ℕ) : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  have hc : N.choose 2 * 2 ≤ N * N := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  have hcR : ((N.choose 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) * N := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hpos
  have hnR : (N : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hN
  have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ 24 := by
    calc (N : ℝ) ^ ((3 : ℝ) / 4) ≤ ((2 : ℝ) ^ 32) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hn0.le hnR (by norm_num)
      _ = 2 ^ 24 := by
          rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsplit : (N : ℝ) * N = (N : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hn0, show (5 : ℝ) / 4 + 3 / 4 = 2 by norm_num, Real.rpow_two, sq]
  have h54 : 0 ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hn0.le _
  have hmul : (N : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4)
      ≤ (N : ℝ) ^ ((5 : ℝ) / 4) * 2 ^ 24 := mul_le_mul_of_nonneg_left h34 h54
  rw [detUpperConst]
  nlinarith

/-- info: 'TriangleHeadlineVerification.detection_budget_vs_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.detection_budget_vs_pairs

end Upper

/-! ## The upper bound in the standard XOR model -/

section Plain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.Triangle.Lower QuantumQueryProblems.Triangle.Upper
  QuantumQueryProblems.Triangle.Plain

theorem check_detection_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      (t : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t) :=
  QuantumQueryProblems.Triangle.Plain.detection_upper_plain hN

/-- info: 'TriangleHeadlineVerification.check_detection_upper_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detection_upper_plain

theorem check_finding_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) ≤ 2 * findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t) :=
  QuantumQueryProblems.Triangle.Plain.finding_upper_plain hN

/-- info: 'TriangleHeadlineVerification.check_finding_upper_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_finding_upper_plain

theorem check_theorem_5_1_plain {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : PAlg (Coord G) (V × V × V) W) (t : ℕ) :
    Real.sqrt (∑ ty, (posMix G q).mass ty *
        goodProb A.readout (fun o => TriOut G ty.2 o) (A.state ty.2 t))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) :=
  QuantumQueryProblems.Triangle.Plain.theorem_5_1_plain G q hp hlog A t

/-- info: 'TriangleHeadlineVerification.check_theorem_5_1_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_theorem_5_1_plain

theorem check_theorem_1_1_plain {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t :=
  QuantumQueryProblems.Triangle.Plain.theorem_1_1_plain hN A t hA

/-- info: 'TriangleHeadlineVerification.check_theorem_1_1_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_theorem_1_1_plain

theorem check_detection_lower_plain {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  QuantumQueryProblems.Triangle.Plain.detection_lower_plain hN A t hA

/-- info: 'TriangleHeadlineVerification.check_detection_lower_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_detection_lower_plain

/-- The standard read: the bit of a pair of distinct vertices is `true` iff it is an edge. -/
theorem offRead_unfold {N : ℕ} (G : SimpleGraph (Fin N)) (e : OffDiag N) :
    offRead G e = true ↔ e.1 ∈ G.edgeSet := by
  simp [offRead, adjRead]

/-- info: 'TriangleHeadlineVerification.offRead_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.offRead_unfold

/-- **The standard model needs two vertices.** With fewer than two vertices there is no pair of
distinct vertices, so the basis of the standard model is empty and no algorithm exists. -/
theorem no_plain_algorithm_below_two {N : ℕ} (hN : N < 2) (O W : Type) [Fintype W]
    [DecidableEq W] : IsEmpty (PAlg (OffDiag N) O W) := by
  have hE : IsEmpty (OffDiag N) := ⟨fun ⟨e, he⟩ => he (by
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.mk_isDiag_iff]
      exact Fin.ext (by omega))⟩
  refine ⟨fun A => ?_⟩
  have h := A.init_isQState
  simp [IsQState, qNormSq] at h

/-- info: 'TriangleHeadlineVerification.no_plain_algorithm_below_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.no_plain_algorithm_below_two

/-- Equivalent predicates have the same good mass. -/
theorem goodProb_congr_pred {H O : Type} [Fintype H] [DecidableEq H] (rd : H → O)
    (P P' : O → Prop) [DecidablePred P] [DecidablePred P'] (h : ∀ y, P y ↔ P' y)
    (ψ : H → ℂ) : goodProb rd P ψ = goodProb rd P' ψ := by
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun x _ => by simp only [h]

/-- info: 'TriangleHeadlineVerification.goodProb_congr_pred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.goodProb_congr_pred

/-- **[CLM] Theorem 5.1 in the paper's own terms.** In the standard model on the `N(N − 1)/2`
pairs of distinct vertices, the bounded-error (error `1/3`) query complexity of deciding whether
an `N`-vertex graph has a triangle is attained by some algorithm and is at most `K_D N^{5/4}`. -/
theorem clm_query_complexity_le {N : ℕ} (hN : 2 ≤ N) :
    (PlainQueryCounts (offRead : SimpleGraph (Fin N) → OffDiag N → Bool)
        (fun G => triDetect N (adjRead G)) (1 / 3)).Nonempty ∧
      (plainQQueryOn (offRead : SimpleGraph (Fin N) → OffDiag N → Bool)
        (fun G => triDetect N (adjRead G)) (1 / 3) : ℝ)
        ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨W, hW, hW', A, t, ht, hA⟩ := detection_upper_plain hN
  have hmem : t ∈ PlainQueryCounts (offRead : SimpleGraph (Fin N) → OffDiag N → Bool)
      (fun G => triDetect N (adjRead G)) (1 / 3) := by
    refine ⟨W, hW, hW', A, fun G => ?_⟩
    have h := hA G
    rw [goodProb_congr_pred _ _ (fun b => b = triDetect N (adjRead G)) (fun b => by
      unfold IsDetectOut
      rw [← triDetect_adjRead]
      cases b <;> cases triDetect N (adjRead G) <;> simp), goodProb_eq] at h
    linarith
  refine ⟨⟨t, hmem⟩, ?_⟩
  have hle : plainQQueryOn (offRead : SimpleGraph (Fin N) → OffDiag N → Bool)
      (fun G => triDetect N (adjRead G)) (1 / 3) ≤ t := Nat.sInf_le hmem
  exact (Nat.cast_le.mpr hle).trans ht

/-- info: 'TriangleHeadlineVerification.clm_query_complexity_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.clm_query_complexity_le

end Plain

/-! ## The two papers together -/

section Together

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower QuantumQueryProblems.Triangle.Upper

/-- **An XOR finder.** Simulating each value query of the finder of `finding_upper` by two XOR
queries gives an XOR algorithm that finds a triangle with probability at least `2/3` on every graph
that has one, within `2 K_F N^{5/4}` queries. In particular Theorem 1.1 is not vacuous. -/
theorem xor_finder_exists {N : ℕ} (hN : 1 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) ≤ 2 * findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G := by
  obtain ⟨W, hW, hW', A, q, hq, hA⟩ := finding_upper hN
  refine ⟨_, inferInstance, inferInstance, A.simToXor q, 2 * q, ?_, fun G hG => ?_⟩
  · push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by norm_num)
  · rw [xorSuccessProbOn_simToXor]
    exact hA G hG

/-- info: 'TriangleHeadlineVerification.xor_finder_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xor_finder_exists

/-- **The least number of value queries for finding.** For `N ≥ 3·10⁸`, some value-oracle
algorithm finds a triangle with probability at least `2/3` on every `N`-vertex graph that has
one, and the least number of queries with which this is possible lies between
`N^{13/12}/100000` and `K_F N^{5/4}`. -/
theorem finding_query_complexity_bounds {N : ℕ} (hN : 300000000 ≤ N) :
    let S : Set ℕ := {t | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W),
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A t adjRead (fun G o => IsTriangleOut G o) G}
    S.Nonempty ∧ (N : ℝ) ^ ((13 : ℝ) / 12) / 100000 ≤ ((sInf S : ℕ) : ℝ) ∧
      ((sInf S : ℕ) : ℝ) ≤ findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  intro S
  obtain ⟨W, hW, hW', A, q, hq, hA⟩ := finding_upper (N := N) (by omega)
  have hqS : q ∈ S := ⟨W, hW, hW', A, hA⟩
  have hne : S.Nonempty := ⟨q, hqS⟩
  refine ⟨hne, ?_, ?_⟩
  · obtain ⟨W', hW1, hW2, A', hA'⟩ := Nat.sInf_mem hne
    exact theorem_1_1_std hN A' _ hA'
  · exact (Nat.cast_le.mpr (Nat.sInf_le hqS)).trans hq

/-- info: 'TriangleHeadlineVerification.finding_query_complexity_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.finding_query_complexity_bounds

/-- **The least number of XOR queries for finding.** The same as
`finding_query_complexity_bounds`, with the XOR oracle: the least number lies between
`N^{13/12}/50000` and `2 K_F N^{5/4}`. -/
theorem xor_finding_query_complexity_bounds {N : ℕ} (hN : 300000000 ≤ N) :
    let S : Set ℕ := {t | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W),
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G}
    S.Nonempty ∧ (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ ((sInf S : ℕ) : ℝ) ∧
      ((sInf S : ℕ) : ℝ) ≤ 2 * findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) := by
  intro S
  obtain ⟨W, hW, hW', A, q, hq, hA⟩ := xor_finder_exists (N := N) (by omega)
  have hqS : q ∈ S := ⟨W, hW, hW', A, hA⟩
  have hne : S.Nonempty := ⟨q, hqS⟩
  refine ⟨hne, ?_, ?_⟩
  · obtain ⟨W', hW1, hW2, A', hA'⟩ := Nat.sInf_mem hne
    exact theorem_1_1 hN A' _ hA'
  · exact (Nat.cast_le.mpr (Nat.sInf_le hqS)).trans hq

/-- info: 'TriangleHeadlineVerification.xor_finding_query_complexity_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.xor_finding_query_complexity_bounds

/-- The decimal constants on the page. -/
theorem decimal_constants :
    (300000000 : ℕ) = 3 * 10 ^ 8 ∧ (20000000000000000 : ℕ) = 2 * 10 ^ 16 ∧
      (40000000000000000 : ℕ) = 4 * 10 ^ 16 ∧ (100000000000 : ℕ) = 10 ^ 11 := by
  norm_num

/-- info: 'TriangleHeadlineVerification.decimal_constants' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.decimal_constants

end Together

/-! ## Corollary 1.2: detecting a fixed connected non-bipartite subgraph -/

section Corollary12

open QuantumQueryComplexity
open QuantumQueryProblems.Triangle.Lower
open scoped SimpleGraph

theorem check_corollary_1_2 {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  QuantumQueryProblems.Triangle.Lower.corollary_1_2 H hconn hbip hN A t hA

/-- info: 'TriangleHeadlineVerification.check_corollary_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.check_corollary_1_2

theorem check_corollary_1_2_std {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t :=
  QuantumQueryProblems.Triangle.Lower.corollary_1_2_std H hconn hbip hN A t hA

/-- info: 'TriangleHeadlineVerification.check_corollary_1_2_std' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_corollary_1_2_std

theorem check_exists_triangle_reduction {U : Type} [Finite U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) :
    ∃ col : U → Fin 3, ∀ (V : Type) (G : SimpleGraph V),
      (H ⊑ triRed H col G ↔ ¬ G.CliqueFree 3) :=
  QuantumQueryProblems.Triangle.Lower.exists_triangle_reduction H hconn hbip

/-- info: 'TriangleHeadlineVerification.check_exists_triangle_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_exists_triangle_reduction

/-- `H ⊑ G`: some injective map from the vertices of `H` to those of `G` sends every edge of `H`
to an edge of `G`. -/
theorem isContained_iff_exists_injective {U : Type} (H : SimpleGraph U) {N : ℕ}
    (G : SimpleGraph (Fin N)) :
    H ⊑ G ↔ ∃ f : U → Fin N, Function.Injective f ∧ ∀ u v, H.Adj u v → G.Adj (f u) (f v) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c, c.injective, fun u v h => c.toHom.map_adj h⟩
  · rintro ⟨f, hf, hadj⟩
    exact ⟨⟨⟨f, fun {u v} h => hadj u v h⟩, hf⟩⟩

/-- info: 'TriangleHeadlineVerification.isContained_iff_exists_injective' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.isContained_iff_exists_injective

/-- The hypotheses on `H` can be met: the triangle `K₃` is connected and not 2-colourable. -/
theorem triangle_connected_not_bipartite :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
  refine ⟨SimpleGraph.connected_top_iff.mpr ⟨0⟩, fun h => ?_⟩
  have := h.card_le_of_pairwise_adj (id : Fin 3 → Fin 3)
    (fun i j hij => (SimpleGraph.top_adj i j).mpr hij)
  simp at this

/-- info: 'TriangleHeadlineVerification.triangle_connected_not_bipartite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.triangle_connected_not_bipartite

/-- With `H = K₃`, a correct output for detecting `H` is a correct output for detecting a
triangle. -/
theorem isSubgraphDetectOut_triangle_iff {N : ℕ} (G : SimpleGraph (Fin N)) (b : Bool) :
    IsSubgraphDetectOut (⊤ : SimpleGraph (Fin 3)) G b ↔ IsDetectOut G b := by
  unfold IsSubgraphDetectOut IsDetectOut
  rw [SimpleGraph.not_cliqueFree_iff_top_isContained]

/-- info: 'TriangleHeadlineVerification.isSubgraphDetectOut_triangle_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.isSubgraphDetectOut_triangle_iff

/-- A connected graph has a vertex, so the denominator `2|U|` is positive. -/
theorem card_pos_of_connected {U : Type} [Fintype U] {H : SimpleGraph U} (hconn : H.Connected) :
    0 < Fintype.card U :=
  Fintype.card_pos_iff.mpr hconn.nonempty

/-- info: 'TriangleHeadlineVerification.card_pos_of_connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.card_pos_of_connected

/-- The bound is `c N^{13/12}` with `c = 1/(2·10¹⁶ (2k)^{13/12})`. -/
theorem corollary_bound_eq (N k : ℕ) :
    ((N : ℝ) / (2 * k)) ^ ((13 : ℝ) / 12) / 20000000000000000
      = (N : ℝ) ^ ((13 : ℝ) / 12) / (20000000000000000 * (2 * k) ^ ((13 : ℝ) / 12)) := by
  rw [Real.div_rpow (by positivity) (by positivity)]
  ring

/-- info: 'TriangleHeadlineVerification.corollary_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.corollary_bound_eq

/-- For `K₃` (`k = 3`) the bound is at most the bound of `detection_lower`. -/
theorem triangle_case_bound_le (N : ℕ) :
    ((N : ℝ) / (2 * Fintype.card (Fin 3))) ^ ((13 : ℝ) / 12) / 20000000000000000
      ≤ (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 := by
  rw [Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg N) (by norm_num))
    (by norm_num)

/-- info: 'TriangleHeadlineVerification.triangle_case_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.triangle_case_bound_le

/-- `n = ⌊N/k⌋` is at least `N/(2k)` once `N ≥ k ≥ 1`. -/
theorem half_le_floor_div {N k : ℕ} (hk : 0 < k) (hNk : k ≤ N) :
    (N : ℝ) / (2 * k) ≤ ((N / k : ℕ) : ℝ) := by
  have h1 : N < N / k * k + k := Nat.lt_div_mul_add hk
  have h2 : 1 ≤ N / k := (Nat.one_le_div_iff hk).mpr hNk
  have h3 : N ≤ N / k * (2 * k) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h3

/-- info: 'TriangleHeadlineVerification.half_le_floor_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TriangleHeadlineVerification.half_le_floor_div

/-- The hypothesis `hA` can be met: for every `H` and every `N`, some XOR algorithm on a finite
workspace detects `H` with probability at least `2/3` on every `N`-vertex graph. -/
theorem subgraph_detector_exists {U : Type} (H : SimpleGraph U) (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W)
      (t : ℕ), ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G := by
  classical
  have hdet : ∀ G G' : SimpleGraph (Fin N), adjRead G = adjRead G' →
      decide (H ⊑ G) = decide (H ⊑ G') := by
    intro G G' h
    have hG : G = G' := by
      ext u v
      rw [← adjRead_mk G u v, ← adjRead_mk G' u v, h]
    rw [hG]
  obtain ⟨t, W, _, _, A, hA⟩ := xorQueryCounts_nonempty (ε := 1 / 3) hdet (by norm_num)
  refine ⟨W, inferInstance, inferInstance, A, t, fun G => ?_⟩
  have h1 := hA G
  rw [xorSuccessProbOn, QuantumQueryProblems.Triangle.Lower.goodProb_congr_pred _ _
    (fun b => b = decide (H ⊑ G)) (fun b => by cases b <;> simp [IsSubgraphDetectOut]) _, goodProb_eq]
  linarith

/-- info: 'TriangleHeadlineVerification.subgraph_detector_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.subgraph_detector_exists

end Corollary12

section Corollary12Plain

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.Triangle.Lower QuantumQueryProblems.Triangle.Plain
open scoped SimpleGraph

theorem check_corollary_1_2_plain {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsSubgraphDetectOut H G b) (A.state (offRead G) t)) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  QuantumQueryProblems.Triangle.Plain.corollary_1_2_plain H hconn hbip hN A t hA

/-- info: 'TriangleHeadlineVerification.check_corollary_1_2_plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms TriangleHeadlineVerification.check_corollary_1_2_plain

end Corollary12Plain

end TriangleHeadlineVerification
