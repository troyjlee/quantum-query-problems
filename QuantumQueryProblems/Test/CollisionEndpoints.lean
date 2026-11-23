import QuantumQueryComplexity.Quantum.Solvable
import QuantumQueryProblems.Collision

/-!
# Endpoint statements of the collision bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/CollisionEndpoints.lean

The endpoints of `docs/collision/PLAN.md` are restated here in full, with every hypothesis and
constant written out, and each restatement is proved by the theorem it restates. A change that
weakens an endpoint, or changes what it says, breaks this file. The axioms of the endpoints are
checked by `CollisionAxioms.lean`.

An input is `x : ι → σ` with `n = |ι|` positions over the alphabet `σ`, promised to be one-to-one
or two-to-one (`Promise ι σ`, observed through `Subtype.val`); `collFun` is `true` exactly on the
two-to-one inputs. Queries go to the library's value oracle (`qQueryOn`, `ComputesWithErrorOn`) or
to its one-hot oracle (`oneHotQQueryOn`). `n^{1/3}` is the real power `(n : ℝ) ^ ((1 : ℝ) / 3)`.

* **Lower bounds** need `n` even (otherwise no input is two-to-one) and `|σ| ≥ n` (Kutin's
  range). They hold for every finite workspace `W`, every algorithm `A` on it and every query
  count `t`.
* **Upper bounds** need `n ≥ 2` and nothing on the range. They are existential: the query
  complexity is the least query count of some algorithm on some finite workspace.
-/

open Finset QuantumQueryComplexity QuantumQueryProblems.Collision

/-! ## The problem -/

/-- `IsTwoToOne x`: every value of `x` is taken by exactly two positions. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (x : ι → σ) :
    IsTwoToOne x ↔ ∀ i, #{j | x j = x i} = 2 :=
  Iff.rfl

/-- The promise: one-to-one or two-to-one inputs. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] :
    Promise ι σ = {x : ι → σ // Function.Injective x ∨ IsTwoToOne x} :=
  rfl

/-- The problem: `true` exactly on two-to-one inputs. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (x : Promise ι σ) : collFun x = decide (IsTwoToOne x.1) :=
  rfl

/-! ## The lower bound (Kutin, Theorem 1.1, two-to-one case) -/

/-- **Degree form**: for `n` even and `|σ| ≥ n`, a real polynomial in the one-hot variables with
values in `[0, 1]` at every input, at most `1/3` on one-to-one inputs and at least `2/3` on
two-to-one inputs has total degree `d` with `n ≤ 10⁶ d³`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    (p : MvPolynomial (ι × σ) ℝ)
    (hbound : ∀ x : ι → σ, 0 ≤ evalBool p (oneHot x) ∧ evalBool p (oneHot x) ≤ 1)
    (hinj : ∀ x : ι → σ, Function.Injective x → evalBool p (oneHot x) ≤ 1 / 3)
    (htwo : ∀ x : ι → σ, IsTwoToOne x → 2 / 3 ≤ evalBool p (oneHot x)) :
    Fintype.card ι ≤ 10 ^ 6 * p.totalDegree ^ 3 :=
  degree_lower heven hσ p hbound hinj htwo

/-- **Algorithm form**: for `n` even and `|σ| ≥ n`, every algorithm deciding collision on the
promise with error at most `1/3` in `t` value queries has `n^{1/3}/200 ≤ t`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3)) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤ t :=
  queries_lower heven hσ A t hA

/-- The algorithm form as a nonexistence statement: the workspace is chosen together with the
algorithm, after the sizes. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W) (t : ℕ),
      (t : ℝ) < (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ∧
      ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (queries_lower heven hσ A t hA).not_gt ht

/-- **Query complexity**: for `n` even and `|σ| ≥ n`, `n^{1/3}/200 ≤ Q_{1/3}(Coll)`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) :=
  qQuery_lower heven hσ

/-! ## The upper bound (Brassard–Høyer–Tapp) -/

/-- **The certificate**: for `1 ≤ k`, `2k ≤ n` and `n ≤ 8k³`, collision has a dual adversary
solution of cost at most `6k`, over any range. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card ι) (h8 : Fintype.card ι ≤ 8 * k ^ 3) :
    HasDualOn (Subtype.val : Promise ι σ → ι → σ) collFun (6 * (k : ℝ)) :=
  hasDualOn_upper hk h2k h8

/-- **Query complexity**: for `n ≥ 2`, over any range, `Q_{1/3}(Coll) ≤ 57344 n^{1/3}`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (hn : 2 ≤ Fintype.card ι) :
    (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
      57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  qQuery_upper hn

/-- The upper bound as an existence statement: some algorithm on some finite workspace decides
collision with error at most `1/3` in at most `57344 n^{1/3}` value queries. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (hn : 2 ≤ Fintype.card ι) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W) (t : ℕ),
      (t : ℝ) ≤ 57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) ∧
      ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) := by
  obtain ⟨W, hW, hWd, A, hA⟩ := exists_computes_qQueryOn_of_det
    (read := (Subtype.val : Promise ι σ → ι → σ)) collFun_det (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨W, hW, hWd, A, _, qQuery_upper hn, hA⟩

/-! ## Both bounds -/

/-- **The `Θ(n^{1/3})` sandwich**: for `n ≥ 2` even and `|σ| ≥ n`,
`n^{1/3}/200 ≤ Q_{1/3}(Coll) ≤ 57344 n^{1/3}`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
        (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  qQuery_sandwich hn heven hσ

/-! ## The one-hot model -/

/-- **One-hot lower bound**: for `n` even and `|σ| ≥ n`, `n^{1/3}/400 ≤ Q^{1-hot}_{1/3}(Coll)`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤
      (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) :=
  oneHotQQuery_lower heven hσ

/-- **One-hot upper bound**: for `n ≥ 2`, `Q^{1-hot}_{1/3}(Coll) ≤ 114688 n^{1/3}`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (hn : 2 ≤ Fintype.card ι) :
    (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
      114688 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  oneHotQQuery_upper hn

/-- **The one-hot sandwich**: for `n ≥ 2` even and `|σ| ≥ n`,
`n^{1/3}/400 ≤ Q^{1-hot}_{1/3}(Coll) ≤ 114688 n^{1/3}`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤
        (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        114688 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  oneHotQQuery_sandwich hn heven hσ
