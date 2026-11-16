import QuantumQueryProblems.WeldedTrees.PermOracle.Registers

/-!
# Simultaneous assignment tests ([WT26, Lemma 3.11], P4)

A family of `m` assignment tests against the permutation registers of `PermOracle.Registers`.
Test `i` names a register `reg` (several tests may name the same register), a direction `inv`, a
point `pt` and a set `vals`: on permutations it holds when `π_reg^{±1}(pt) ∈ vals`, on databases
when `D_reg^{±1}(pt)` is defined and lies in `vals`. A forward test with point `x_j` and set `Y_j`
is the projector `∑_{y ∈ Y_j} Π_{⪰{(x_j, y)}}` of [WT26]; an inverse test with point `y_j` and set
`X_j` is the inverse assignment test `∑_{x ∈ X_j} Π_{⪰{(x, y_j)}}`. The tests may depend on a
control register `C` (the paper's "projectors controlled by an additional register"), and the
number `m` of tests is the same for every control value.

* `testProjP tests` and `testProjD tests`: the projectors `Π_{x→Y,P}` and `Π_{x→Y,I}` (the product
  of the tests, in each control sector).
* `lemma_3_11` (**[WT26, Lemma 3.11]**): if, in every control sector, the registers tested there
  are at level at most `t`, `4(t + m + 4) ≤ s₀`, every tested register has size at least `s₀`,
  and `∑_i |vals_i| ≤ Y` in every control sector, then
  `‖Π_{x→Y,P} ξ‖ ≤ ‖Π_{x→Y,I} I_P ξ‖ + 10 (Y / s₀)^{1/2} ‖ξ‖`. The constant `10` is explicit (the
  paper writes `C`); the error keeps the square-root dependence on the total tested set size.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.PermOracle

open QuantumOracle

attribute [local instance] Classical.propDecidable

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℕ)

/-- An assignment test against register `reg`: in direction `inv = false` it asks
`π_reg(pt) ∈ vals`, in direction `inv = true` it asks `π_reg⁻¹(pt) ∈ vals`. -/
structure AssignTest where
  /-- The tested register. -/
  reg : κ
  /-- The direction: `false` tests `π(pt)`, `true` tests `π⁻¹(pt)`. -/
  inv : Bool
  /-- The tested point. -/
  pt : Fin (s reg)
  /-- The accepted values. -/
  vals : Finset (Fin (s reg))

variable {s}

/-- The test holds for permutation registers `π`. -/
def AssignTest.HoldsP (T : AssignTest s) (π : PermReg s) : Prop :=
  Query.permutationAnswer T.inv (π T.reg) T.pt ∈ T.vals

/-- The test holds for database registers `D`: the tested value is recorded and accepted. -/
def AssignTest.HoldsD (T : AssignTest s) (D : DbReg s) : Prop :=
  ∃ y ∈ T.vals, (if T.inv then (D T.reg).inverse else D T.reg).lookup T.pt = some y

variable {C A : Type*} [Fintype C] [Fintype A] {m : ℕ}

/-- `Π_{x→Y,P}`: in the control sector `c`, the projector onto the permutations passing all tests
`tests c i`. -/
def testProjP (tests : C → Fin m → AssignTest s) :
    EuclideanSpace ℂ ((C × A) × PermReg s) →L[ℂ] EuclideanSpace ℂ ((C × A) × PermReg s) :=
  diagProj fun p => ∀ i, (tests p.1.1 i).HoldsP p.2

/-- `Π_{x→Y,I}`: in the control sector `c`, the projector onto the databases passing all tests
`tests c i`. -/
def testProjD (tests : C → Fin m → AssignTest s) :
    EuclideanSpace ℂ ((C × A) × DbReg s) →L[ℂ] EuclideanSpace ℂ ((C × A) × DbReg s) :=
  diagProj fun p => ∀ i, (tests p.1.1 i).HoldsD p.2

/-- **[WT26, Lemma 3.11]**, with coherent control and inverse tests: in every control sector `c`,
let the registers tested there be at level at most `t` (in the sector `c` of `ξ`), let
`4(t + m + 4) ≤ s₀ ≤ s_reg` for every tested register, and `∑_i |vals_i| ≤ Y` in every control
sector. Then
`‖Π_{x→Y,P} ξ‖ ≤ ‖Π_{x→Y,I} I_P ξ‖ + 10 (Y / s₀)^{1/2} ‖ξ‖`. -/
theorem lemma_3_11 (tests : C → Fin m → AssignTest s) (t s₀ Y : ℕ)
    (hs₀ : 4 * (t + m + 4) ≤ s₀) (hreg : ∀ c i, s₀ ≤ s (tests c i).reg)
    (hY : ∀ c, ∑ i, (tests c i).vals.card ≤ Y)
    (ξ : EuclideanSpace ℂ ((C × A) × PermReg s))
    (hξ : ∀ c i, SupportedAt s (C × A) (tests c i).reg (levelLE (s (tests c i).reg) t)
      (diagProj (fun p => p.1.1 = c) ξ)) :
    ‖testProjP tests ξ‖ ≤
      ‖testProjD tests (prodIso s (C × A) ξ)‖ + 10 * Real.sqrt ((Y : ℝ) / s₀) * ‖ξ‖ := by
  sorry

end QuantumQueryProblems.WeldedTrees.PermOracle
