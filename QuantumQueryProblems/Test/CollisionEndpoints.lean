import QuantumQueryComplexity.Quantum.Solvable
import QuantumQueryProblems.Collision

/-!
# Endpoint statements of the collision bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/CollisionEndpoints.lean

The endpoints of `docs/collision/PLAN.md` are restated here in full, with every hypothesis and
constant written out, and each restatement is proved by the theorem it restates. So are the public
facts they rest on: the problem's definitions and relabelling facts, the counting identities, and
Kutin's symmetrization (Lemma 2.2) with the definitions of the symmetrized value and of Kutin's
input. A change that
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

/-! ## The problem and its basic facts -/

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

/-- With at least one position, an injective input is not two-to-one. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Nonempty ι]
    {x : ι → σ} (hx : Function.Injective x) : ¬ IsTwoToOne x :=
  not_isTwoToOne_of_injective hx

/-- With at least one position, `collFun` is `false` on injective inputs. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Nonempty ι]
    (x : Promise ι σ) (hx : Function.Injective x.1) : collFun x = false :=
  collFun_of_injective x hx

/-- `collFun` is `true` on two-to-one inputs. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (x : Promise ι σ) (hx : IsTwoToOne x.1) : collFun x = true :=
  collFun_of_isTwoToOne x hx

/-- Relabelling positions and values preserves injectivity. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {x : ι → σ}
    (hx : Function.Injective x) (π : Equiv.Perm ι) (τ : Equiv.Perm σ) :
    Function.Injective (τ ∘ x ∘ π) :=
  injective_perm_comp hx π τ

/-- Relabelling positions and values preserves two-to-one inputs. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {x : ι → σ}
    (hx : IsTwoToOne x) (π : Equiv.Perm ι) (τ : Equiv.Perm σ) : IsTwoToOne (τ ∘ x ∘ π) :=
  hx.perm_comp π τ

/-- `collFun` is determined by the observed input. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] :
    ∀ x y : Promise ι σ, (Subtype.val x : ι → σ) = Subtype.val y → collFun x = collFun y :=
  collFun_det

/-! ## Counting -/

/-- Averaging a function of `π • e` over the permutations of `α` is averaging it over all
embeddings: `|δ ↪ α| · ∑_π G(π • e) = |Perm α| · ∑_φ G(φ)`. -/
example {δ α : Type} [Fintype δ] [DecidableEq δ] [Fintype α] [DecidableEq α] (e : δ ↪ α)
    (G : (δ ↪ α) → ℝ) :
    (Fintype.card (δ ↪ α) : ℝ) * ∑ π : Equiv.Perm α, G (π • e) =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ φ : δ ↪ α, G φ :=
  card_embedding_mul_sum_perm e G

/-- Embeddings into pairwise disjoint targets number a product of falling factorials. -/
example {δ κ β : Type} [Fintype δ] [DecidableEq δ] [Fintype κ] [DecidableEq κ] [Fintype β]
    [DecidableEq β] (c : δ → κ) (A : κ → Finset β)
    (hA : Pairwise fun l l' => Disjoint (A l) (A l')) :
    #{φ : δ ↪ β | ∀ d, φ d ∈ A (c d)} = ∏ l, (#(A l)).descFactorial #{d | c d = l} :=
  card_embedding_mem_disjoint c A hA

/-- The falling factorial as a real product. -/
example (x s : ℕ) : ((x.descFactorial s : ℕ) : ℝ) = ∏ r ∈ range s, ((x : ℝ) - r) :=
  cast_descFactorial_eq_prod x s

/-! ## Kutin's symmetrization (Lemma 2.2) -/

/-- The symmetrized value: the average of `p` at the one-hot points of all relabellings. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial (ι × σ) ℝ) (x : ι → σ) :
    symAvg p x = (∑ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ, evalBool p (oneHot (τ ∘ x ∘ π))) /
      ((Fintype.card (Equiv.Perm ι) : ℝ) * Fintype.card (Equiv.Perm σ)) :=
  rfl

/-- An upper bound at every relabelling bounds the symmetrized value. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {p : MvPolynomial (ι × σ) ℝ} {x : ι → σ} {c : ℝ}
    (h : ∀ (π : Equiv.Perm ι) (τ : Equiv.Perm σ), evalBool p (oneHot (τ ∘ x ∘ π)) ≤ c) :
    symAvg p x ≤ c :=
  symAvg_le h

/-- A lower bound at every relabelling bounds the symmetrized value. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {p : MvPolynomial (ι × σ) ℝ} {x : ι → σ} {c : ℝ}
    (h : ∀ (π : Equiv.Perm ι) (τ : Equiv.Perm σ), c ≤ evalBool p (oneHot (τ ∘ x ∘ π))) :
    c ≤ symAvg p x :=
  le_symAvg h

/-- Kutin's input: the positions are split by an equivalence into `q₁` blocks of size `a` and
`q₂` blocks of size `b` (`kutinEquiv`), and each block gets its own value through an embedding of
the block labels (`kutinValues`). -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {q₁ a q₂ b : ℕ}
    (h : q₁ * a + q₂ * b = Fintype.card ι) (hσ : q₁ + q₂ ≤ Fintype.card σ) (i : ι) :
    kutinFun h hσ i =
      (kutinValues hσ : Fin q₁ ⊕ Fin q₂ ↪ σ)
        (Sum.map Prod.fst Prod.fst
          ((kutinEquiv h : ι ≃ (Fin q₁ × Fin a) ⊕ (Fin q₂ × Fin b)) i)) :=
  rfl

/-- The fibre of Kutin's input over the label of a block has the block's size (`a` for the first
`q₁` blocks, `b` for the other `q₂`). -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {q₁ a q₂ b : ℕ}
    (h : q₁ * a + q₂ * b = Fintype.card ι) (hσ : q₁ + q₂ ≤ Fintype.card σ)
    (w : Fin q₁ ⊕ Fin q₂) :
    #{i | kutinFun h hσ i = kutinValues hσ w} = Sum.elim (fun _ => a) (fun _ => b) w :=
  card_kutinFun_fibre h hσ w

/-- With blocks of size one, Kutin's input is one-to-one. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {q₁ q₂ : ℕ}
    (h : q₁ * 1 + q₂ * 1 = Fintype.card ι) (hσ : q₁ + q₂ ≤ Fintype.card σ) :
    Function.Injective (kutinFun h hσ) :=
  kutinFun_injective h hσ

/-- With blocks of size two, Kutin's input is two-to-one. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {q₁ q₂ : ℕ}
    (h : q₁ * 2 + q₂ * 2 = Fintype.card ι) (hσ : q₁ + q₂ ≤ Fintype.card σ) :
    IsTwoToOne (kutinFun h hσ) :=
  kutinFun_isTwoToOne h hσ

/-- **Lemma 2.2**: one polynomial `R` in three variables, of total degree at most that of `p`,
chosen before the parameters, takes the symmetrized value of `p` at Kutin's input at
`(q₁ a, a, b)`, for every `q₁ a + q₂ b = n` with `q₁ + q₂ ≤ |σ|`. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial (ι × σ) ℝ) :
    ∃ R : MvPolynomial (Fin 3) ℝ, R.totalDegree ≤ p.totalDegree ∧
      ∀ (q₁ a q₂ b : ℕ) (h : q₁ * a + q₂ * b = Fintype.card ι)
        (hσ : q₁ + q₂ ≤ Fintype.card σ),
        MvPolynomial.eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] R = symAvg p (kutinFun h hσ) :=
  exists_symm_polynomial p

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
