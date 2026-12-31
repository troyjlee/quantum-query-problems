import QuantumQueryProblems.FourCycle

/-!
# Statement checks: G1 of the subgraph plan (the certificate search theorem)

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/CertificateSearch.lean

Each `example` restates a statement of G1 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
(section 7), the certificate search theorem of Gilani and Zhou (arXiv 2609.40263v2, Section 3),
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file; the first section pins the new definitions by `rfl`:

* the definitions: the Bernoulli law, the record factors and the database transform, `toggle`,
  the entries of `R_j`, the moments, the conditioning map on inputs and on database coefficients,
  the output projectors, success, the low and high projectors, the crossing family, the low
  families, the query on database coefficients, the boundary operator and the progress;
* Parseval in the database basis and the moments `⟨C(N, k)⟩ ≤ C(t, k)(2√(p(1−p)))^k`
  [GZ, Lemma 3.4];
* the conditioning map: its norm on database coefficients [GZ, (3.3)], the normalization
  `‖T_C ψ_t‖ = 1` [GZ, Lemma 3.5] and the averaging identity `∑_C ‖Π_C^{out} T_C f‖² = σ/p^q`;
* progress across a threshold [GZ, Lemma 3.6, both parts], the conditioning norm below threshold
  [GZ, Lemma 3.7], the boundary crossing bound [GZ, Lemma 3.8];
* Theorem 3.1, Corollary 3.2, and the plan's G1 form in the XOR and value-oracle models;
* the hypotheses can hold for every family (`i = 0`, `δ = |F|`, the sets of at most `d`
  elements).
-/

open QuantumQueryComplexity QuantumQueryComplexity.FinDist
open scoped Matrix
open QuantumQueryProblems.FourCycle.Subgraph.Certificates

/-! ## The definitions -/

example {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FinDist (ι → Bool)) (p : ℝ) :
    IsBern ρ p ↔ (0 < p ∧ p < 1 ∧ ∀ x, ρ.mass x = bernMass p x) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

example {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (S : Finset ι) (i : ι) (a : Bool) :
    recFac p S i a = if i ∈ S then bernEta p a else bernOmega p a :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FinDist (ι → Bool)) (p : ℝ)
    (S : Finset ι) (x : ρ.Supp) :
    dbMat ρ p S x = bernVec p S x.1 :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (S : Finset ι) :
    toggle j S = if j ∈ S then S.erase j else insert j S :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (j : ι) (S : Finset ι) :
    phaseCoef p j S = if j ∈ S then 2 * p - 1 else 1 - 2 * p :=
  rfl

example (p : ℝ) : offCoef p = 2 * Real.sqrt p * Real.sqrt (1 - p) :=
  rfl

example {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] (k : ℕ)
    (g : JVec (Finset ι) B) :
    dbMoment k g = ∑ S, (S.card.choose k : ℝ) * qNormSq (g S) :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (C : Finset ι) (x : ι → Bool) :
    AllOne C x ↔ ∀ j ∈ C, x j = true :=
  Iff.rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (C : Finset ι) (x : ι → Bool) :
    condWt p C x = if AllOne C x then (Real.sqrt p ^ C.card)⁻¹ else 0 :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FinDist (ι → Bool)) (p : ℝ)
    (C : Finset ι) :
    condMat ρ p C = Matrix.diagonal fun x => (condWt p C x.1 : ℂ) :=
  rfl

example (p : ℝ) : condEta p = Real.sqrt (1 - p) / Real.sqrt p :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (C U S : Finset ι) :
    condDb p C U S = if S \ C = U then (((-condEta p) ^ (S ∩ C).card : ℝ) : ℂ) else 0 :=
  rfl

example {ι X B : Type} [Fintype ι] [DecidableEq ι] (rd : B → Finset ι) (C : Finset ι)
    (g : JVec X B) (x : X) (b : B) :
    outMask rd C g x b = if rd b = C then g x b else 0 :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (x : ι → Bool)
    (C : Finset ι) :
    Found F x C ↔ C ∈ F ∧ AllOne C x :=
  Iff.rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (L : Finset ι → Finset (Finset ι)) (C : Finset ι) :
    loDiag L C = Matrix.diagonal fun S => if S ∩ C ∈ L C then 1 else 0 :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (L : Finset ι → Finset (Finset ι)) (C : Finset ι) :
    hiDiag L C = Matrix.diagonal fun S => if S ∩ C ∈ L C then 0 else 1 :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (C U : Finset ι) :
    fibre C U = Finset.univ.filter fun S => S \ C = U :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι))
    (j : ι) (S : Finset ι) :
    crossing F L j S = F.filter fun C => S ∩ C ∈ L C ∧ insert j S ∩ C ∉ L C :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι)) (d : ℕ) :
    LowFamilies F L d ↔ ((∀ C ∈ F, (L C).Nonempty) ∧ (∀ C ∈ F, ∀ A ∈ L C, ∀ A' ⊆ A, A' ∈ L C)
      ∧ ∀ C ∈ F, ∀ A ∈ L C, A.card ≤ d) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (ρ : FinDist (ι → Bool)) (p : ℝ) (g : JVec (Finset ι) (QBasis ι Bool W)) :
    dbQuery ρ p g
      = dbMat ρ p * jOracle phaseOracleMat (fun x : ρ.Supp => x.1) ((dbMat ρ p)ᴴ * g) :=
  rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (ρ : FinDist (ι → Bool)) (p : ℝ) (L : Finset ι → Finset (Finset ι)) (C : Finset ι)
    (g : JVec (Finset ι) (QBasis ι Bool W)) :
    bdry ρ p L C g
      = condDb p C * (hiDiag L C * dbQuery ρ p g - dbQuery ρ p (hiDiag L C * g)) :=
  rfl

example {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    (F : Finset (Finset ι)) (L : Finset ι → Finset (Finset ι)) (p : ℝ) (g : JVec (Finset ι) B) :
    progress F L p g
      = Real.sqrt ((F.card : ℝ)⁻¹ * ∑ C ∈ F, jNormSq (condDb p C * (hiDiag L C * g))) :=
  rfl

/-! ## The database basis and the moments -/

example {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsBern (FinDist.bern p hp0.le hp1.le : FinDist (ι → Bool)) p :=
  isBern_bern hp0 hp1

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    (hρ : IsBern ρ p) {B : Type} [Fintype B] [DecidableEq B] (f : JVec ρ.Supp B) :
    jNormSq (dbMat ρ p * f) = jNormSq f :=
  jNormSq_dbMat_mul hρ f

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    {W : Type} [Fintype W] [DecidableEq W] (hρ : IsBern ρ p) {O : Type} (A : QAlg ι Bool O W)
    (t k : ℕ) :
    dbMoment k (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
      ≤ (t.choose k : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ k :=
  dbMoment_jointXorState_le hρ A t k

/-! ## The conditioning map -/

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    (hρ : IsBern ρ p) (C : Finset ι) {B : Type} [Fintype B] [DecidableEq B]
    (f : JVec ρ.Supp B) :
    jNormSq (condMat ρ p C * f) = jNormSq (condDb p C * (dbMat ρ p * f)) :=
  jNormSq_condMat_mul hρ C f

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    (hρ : IsBern ρ p) (C : Finset ι) {O W : Type} [DecidableEq O] [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool O W) (t : ℕ) :
    jNormSq (condMat ρ p C * ρ.jointXorState (fun x => x) A t) = 1 :=
  jNormSq_condMat_mul_jointXorState hρ C A t

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    (hρ : IsBern ρ p) {q : ℕ} (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q) {B : Type}
    [Fintype B] [DecidableEq B] (rd : B → Finset ι) (f : JVec ρ.Supp B) :
    ∑ C ∈ F, jNormSq (outMask rd C (condMat ρ p C * f))
      = jNormSq (ρ.goodMask rd (Found F) f) / p ^ q :=
  sum_jNormSq_outMask_condMat hρ F hFq rd f

/-! ## Progress, the low norm and the boundary -/

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    {W : Type} [Fintype W] [DecidableEq W] (hρ : IsBern ρ p) {q : ℕ} (F : Finset (Finset ι))
    (hFq : ∀ C ∈ F, C.card = q) (L : Finset ι → Finset (Finset ι)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ C ∈ F, ∀ h : JVec (Finset ι) (QBasis ι Bool W),
      jNormSq (condDb p C * (loDiag L C * h)) ≤ Λ ^ 2 * jNormSq h)
    (A : QAlg ι Bool (Finset ι) W) (t : ℕ) :
    Real.sqrt (ρ.avgXorSuccessProb A t (fun x => x) (Found F) / (F.card * p ^ q))
      ≤ Λ / Real.sqrt F.card + progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A t) :=
  sqrt_success_le hρ F hFq L hΛ0 hΛ A t

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    {W : Type} [Fintype W] [DecidableEq W] (hρ : IsBern ρ p) (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι)) {O : Type} (A : QAlg ι Bool O W) (t : ℕ) :
    progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A (t + 1))
      ≤ progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
        + Real.sqrt ((F.card : ℝ)⁻¹ * ∑ C ∈ F,
            jNormSq (bdry ρ p L C
              (dbMat ρ p * wsOp hadAns (ρ.jointXorState (fun x => x) A t)))) :=
  progress_succ_le hρ F L A t

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    (hρ : IsBern ρ p) (L : Finset ι → Finset (Finset ι)) (C : Finset ι) {B : Type} [Fintype B]
    [DecidableEq B] (f : JVec ρ.Supp B) :
    jNormSq (condMat ρ p C * ((dbMat ρ p)ᴴ * (loDiag L C * (dbMat ρ p * f))))
      ≤ (∑ A ∈ C.powerset, if A ∈ L C then ((1 - p) / p) ^ A.card else 0) * jNormSq f :=
  jNormSq_condMat_lowProj_le hρ L C f

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    (hρ : IsBern ρ p) (L : Finset ι → Finset (Finset ι)) (C : Finset ι) {d : ℕ}
    (hd : ∀ A ∈ L C, A.card ≤ d) {B : Type} [Fintype B] [DecidableEq B] (f : JVec ρ.Supp B) :
    jNormSq (condMat ρ p C * ((dbMat ρ p)ᴴ * (loDiag L C * (dbMat ρ p * f))))
      ≤ 2 ^ C.card / p ^ d * jNormSq f :=
  jNormSq_condMat_lowProj_le_pow hρ L C hd f

example {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}
    {W : Type} [Fintype W] [DecidableEq W] (hρ : IsBern ρ p) {q d i : ℕ} (hdq : d < q)
    {δ : ℝ} (hδ : 0 ≤ δ) (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q)
    (L : Finset ι → Finset (Finset ι)) (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    (g : JVec (Finset ι) (QBasis ι Bool W)) :
    ∑ C ∈ F, jNormSq (bdry ρ p L C g) ≤ 4 * (q - 1).choose d * δ / p ^ d * dbMoment i g :=
  sum_jNormSq_boundary_le hρ hdq hδ F hFq L hL hcross g

/-! ## The certificate search theorem -/

example {ι : Type} [Fintype ι] [DecidableEq ι] {q d i : ℕ} (hdq : d < q) {δ : ℝ}
    (hδ : 0 ≤ δ) (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q)
    (L : Finset ι → Finset (Finset ι)) (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool (Finset ι) W) (t : ℕ) :
    Real.sqrt ((FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x) (Found F)
        / (F.card * p ^ q))
      ≤ Real.sqrt (2 ^ q / (F.card * p ^ d))
        + Real.sqrt (2 ^ (i + 2) * (q - 1).choose d * δ
            / (i.factorial * F.card * p ^ ((d : ℝ) - i / 2))) * (t : ℝ) ^ (((i : ℝ) + 2) / 2) :=
  certificate_search hdq hδ F hFq L hL hcross hp0 hp1 A t

example {ι : Type} [Fintype ι] [DecidableEq ι] {q d i : ℕ} (hdq : d < q) {δ : ℝ}
    (hδ : 0 < δ) (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q)
    (L : Finset ι → Finset (Finset ι)) (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool (Finset ι) W) (t : ℕ) (hFp : (F.card : ℝ) * p ^ q = 1)
    (hσ : 2 ^ (q + 2) * p ^ (q - d)
      ≤ (FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x) (Found F)) :
    ((i.factorial : ℝ) * (FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x)
        (Found F) / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ ((q : ℝ) - d + i / 2)))
        ^ (1 / ((i : ℝ) + 2)) ≤ t :=
  certificate_search_queries hdq hδ F hFq L hL hcross hp0 hp1 A t hFp hσ

example (q d h : ℕ) (hdq : d < q) (hh : 1 ≤ h) (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ c > 0, ∃ p₀ > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
      (L : Finset ι → Finset (Finset ι)) (δ p : ℝ) {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg ι Bool (Finset ι) W) (t : ℕ) (hp0 : 0 < p) (hp1 : p < 1),
      (∀ C ∈ F, C.card = q) → LowFamilies F L d → 0 < δ →
      (∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose (h - 1))) →
      (F.card : ℝ) * p ^ q = 1 → p ≤ p₀ →
      σ₀ ≤ (FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x) (Found F) →
      c * (δ * p ^ ((q : ℝ) - d + ((h : ℝ) - 1) / 2)) ^ (-1 / ((h : ℝ) + 1)) ≤ t :=
  certificate_search_lower q d h hdq hh σ₀ hσ₀

example (q d h : ℕ) (hdq : d < q) (hh : 1 ≤ h) (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    ∃ c > 0, ∃ p₀ > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
      (L : Finset ι → Finset (Finset ι)) (δ p : ℝ) {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg ι Bool (Finset ι) W) (t : ℕ) (hp0 : 0 < p) (hp1 : p < 1),
      (∀ C ∈ F, C.card = q) → LowFamilies F L d → 0 < δ →
      (∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose (h - 1))) →
      (F.card : ℝ) * p ^ q = 1 → p ≤ p₀ →
      σ₀ ≤ (FinDist.bern p hp0.le hp1.le).avgSuccessProb A t (fun x => x) (Found F) →
      c * (δ * p ^ ((q : ℝ) - d + ((h : ℝ) - 1) / 2)) ^ (-1 / ((h : ℝ) + 1)) ≤ 2 * t :=
  certificate_search_lower_std q d h hdq hh σ₀ hσ₀

/-! ## The hypotheses can hold -/

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (d : ℕ) :
    LowFamilies F (fun C => C.powerset.filter fun A => A.card ≤ d) d :=
  lowFamilies_card_le F d

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι))
    (j : ι) (S : Finset ι) :
    ((crossing F L j S).card : ℝ) ≤ (F.card : ℝ) * (S.card.choose 0) :=
  crossing_card_le_card F L j S
