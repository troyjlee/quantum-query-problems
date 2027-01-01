import QuantumQueryProblems.FourCycle.Subgraph.Host

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: an extra forbidden family for the laws

Milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (decision E-D2): the input laws of
`Subgraph.Laws` take an extra forbidden family `Fc`. The negative law forbids the copies of `H`
and the sets of `Fc`; the planted law of a copy `C` conditions the prior on "`C` is the only copy
and no set of `Fc` is present". At the critical planting density (`cyclic-patterns.tex`, "At the
critical planting density") `Fc` holds the witnesses of the cap on critical copies only (E1b:
`L_* + 1` critical copies through one slot), not the copies of `H`: a family containing a copy of
`H` is not an `ExtraFamily`, since every set of the family has a slot outside every copy. The
negative law then forbids `slotCopies H ∪ Fc`, the whole legal family of E1b, and the planted law
keeps the cap (`Avoids Fc`) on its inputs as well.

**The family** (`ExtraFamily T H`) is a finite set of slot sets with two conditions:
* every set is nonempty (the library's `CondBern` needs nonempty forbidden sets, so that the
  all-zero input is allowed);
* no set lies inside a copy of `H` (`not_subset`), so that the indicator of a copy avoids the
  family and every planted law is defined. The condition is also necessary: the event "`C` is
  the only copy present and no set of `Fc` is present" is decreasing inside `C`'s completion, so
  it has positive prior probability only if the indicator of `C` belongs to it.

`∅ : ExtraFamily T H` is the empty family; with it the laws are those of S1.

**The old names as the empty case** (`empty_family`). The declarations of the pipeline that
depend on the laws are stated once, in the namespace `Subgraph.Extra`, with an explicit argument
`Fc : ExtraFamily T H`. For such a declaration `Extra.c`, the command `empty_family c` adds the
declaration `c` (the name it had before E1a) as the instance of `Extra.c` at `Fc = ∅`:
* its type is that of `Extra.c` with `Fc := ∅`, in which every application `Extra.d … ∅ …` of
  an earlier declaration of the namespace is written back as `d …` (the earlier `d` must have
  been made by `empty_family`: the command fails otherwise). Since every such `d` is
  definitionally `Extra.d … ∅ …`, the two types are definitionally equal, and the kernel checks
  the new declaration against this type;
* for a definition, its value is the body of `Extra.c` at `Fc := ∅`, written back in the same
  way, so that `c` unfolds to what it unfolded to before E1a, except for the three definitions
  whose body reads the family: `subCB` unfolds to the law with forbidden sets
  `slotCopies H ∪ (∅ : ExtraFamily T H).sets`, `PlantOK` to `UniqueCopy … ∧ Avoids ∅.sets …`, and
  `posDist` to the prior conditioned on `UniqueCopy … ∧ Avoids ∅.sets`; `subCB_forbidden`,
  `plantOK_iff_uniqueCopy` and `posDist_eq_condOn` (`Subgraph.Laws`) rewrite these to the forms of
  S1. For a theorem or a structure the value is `fun … => Extra.c … ∅ …`;
* it is a theorem when its type is a proposition and a definition otherwise (noncomputable when
  `Extra.c` is), an instance when `Extra.c` is one, and it carries the docstring of `Extra.c`.

So the statement of `c` is, symbol for symbol, the statement it had before E1a, and its value is
the new definition at the empty family, definitionally equal to `Extra.c … ∅ …`. The
declarations whose statement changes with `Fc` (the supports and masses of `Subgraph.Laws`, which
gain the conjunct "no set of `Fc` is present", and the planting bound `one_sub_plantErr_le`, which
gains the error term `Extra.famErr`) are written out by hand from their general forms; folding
never uses them, since they are not made by `empty_family` (`emptyFamilyExt`). A structure keeps
its projections through `empty_family`; its constructor and eliminators are written by hand
(`ForestHyp.mk`, a `match_pattern` abbreviation, and `ForestHyp.rec`, `recOn`, `casesOn`).
-/

open Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

open Host

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-- **An extra forbidden family** for the laws of copies of `H` in the host `T`: nonempty slot
sets, none inside a copy of `H`. -/
structure ExtraFamily (T : Host ι W n) (H : SimpleGraph V) where
  /-- The extra forbidden sets. -/
  sets : Finset (Finset ι)
  /-- Every extra set is nonempty. -/
  nonempty : ∀ S ∈ sets, S.Nonempty
  /-- No extra set lies inside a copy of `H`. -/
  not_subset : ∀ S ∈ sets, ∀ C ∈ T.slotCopies H, ¬ S ⊆ C

namespace ExtraFamily

variable {T : Host ι W n} {H : SimpleGraph V}

/-- The empty family: the laws of S1. -/
instance : EmptyCollection (ExtraFamily T H) :=
  ⟨⟨∅, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩⟩

@[simp] theorem sets_empty : (∅ : ExtraFamily T H).sets = ∅ := rfl

theorem ext' {F F' : ExtraFamily T H} (h : F.sets = F'.sets) : F = F' := by
  cases F
  cases F'
  cases h
  rfl

/-- **The indicator of a copy avoids the family**: every set of the family has a slot outside the
copy. -/
theorem avoids_indicator (Fc : ExtraFamily T H) {C : Finset ι} (hC : C ∈ T.slotCopies H) :
    QuantumQueryComplexity.Avoids Fc.sets (fun i => decide (i ∈ C)) := by
  intro S hS
  obtain ⟨k, hkS, hkC⟩ := Finset.not_subset.1 (Fc.not_subset S hS C hC)
  exact ⟨k, hkS, by simpa using hkC⟩

end ExtraFamily

/-- Avoiding the empty family is no condition. -/
@[simp] theorem avoids_empty_sets {T : Host ι W n} {H : SimpleGraph V}
    (x : ι → Bool) : QuantumQueryComplexity.Avoids (∅ : ExtraFamily T H).sets x :=
  fun _ h => absurd h (notMem_empty _)

/-! ## The command `empty_family` -/

section Meta

open Lean Meta Elab Command

/-- The declarations made by `empty_family`: the only old names that folding writes back. A
declaration of an old name written by hand (such as a support lemma, whose statement changes
with `Fc`) is not the general one at `∅`, and is never substituted for it. -/
initialize emptyFamilyExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }

/-- `d` was made by `empty_family`. -/
private def isMadeEmpty (env : Environment) (d : Name) : Bool :=
  (emptyFamilyExt.getState env).contains d

/-- The position of the binder of type `ExtraFamily _ _` in the type `ty`, if any. -/
private def extraIdx? (ty : Expr) : MetaM (Option Nat) :=
  forallTelescope ty fun xs _ => do
    for h : i in [0:xs.size] do
      if (← inferType xs[i]).isAppOf ``ExtraFamily then
        return some i
    return none

/-- `e` is the empty family `∅ : ExtraFamily _ _`. -/
private def isEmptyFamily (e : Expr) : Bool :=
  e.isAppOfArity ``EmptyCollection.emptyCollection 2 && (e.getArg! 0).isAppOf ``ExtraFamily

/-- The namespace of the general declarations. -/
private def extraNs (ns : Name) : Name := ns ++ `Extra

/-- The name `Extra.c` of the general form of `c` (both relative to `ns`), if `n` is one. -/
private def oldName? (ns n : Name) : Option Name :=
  let pre := extraNs ns
  if pre.isPrefixOf n && n != pre then
    some (ns ++ n.replacePrefix pre .anonymous)
  else
    none

/-- One pass of folding: every application `Extra.d a₁ … ∅ … aₖ` whose `∅` sits at the family
position of `Extra.d` becomes `d a₁ … aₖ` (outermost occurrences first). -/
private def foldPass (ns : Name) (env : Environment) (pos : Name → Option (Option Nat))
    (e : Expr) : Expr :=
  e.replace fun s =>
    match s.getAppFn with
    | .const c us =>
      match oldName? ns c, pos c with
      | some d, some (some k) =>
        -- a general declaration with a family argument: drop the argument if it is `∅`
        let args := s.getAppArgs
        if h : k < args.size then
          if isEmptyFamily args[k] && isMadeEmpty env d then
            some (mkAppN (.const d us) (args.eraseIdx k))
          else none
        else none
      | some d, some none =>
        -- a declaration of the namespace without a family argument: rename it
        if isMadeEmpty env d then some (mkAppN (.const d us) s.getAppArgs) else none
      | _, _ => none
    | _ => none

/-- Fold every `Extra.d … ∅ …` of `e` into `d …`; if `strict`, fail if a declaration of the
namespace remains. -/
private def foldEmpty (ns : Name) (e : Expr) (strict : Bool := true) : MetaM Expr := do
  let env ← getEnv
  -- the family positions of the declarations of the namespace occurring in `e`
  let mut pos : Std.HashMap Name (Option Nat) := {}
  for c in e.getUsedConstants do
    if (oldName? ns c).isSome then
      pos := pos.insert c (← extraIdx? (← getConstInfo c).type)
  let mut cur := e
  for _ in [0:256] do
    let next := foldPass ns env (pos[·]?) cur
    if next == cur then break
    cur := next
  -- a remaining declaration of the namespace has no old counterpart (or is not at `∅`)
  if strict then
    for c in cur.getUsedConstants do
      if let some d := oldName? ns c then
        throwError "empty_family: `{c}` remains in the statement: `{d}` is not declared yet, or \
          its family argument is not `∅`"
  return cur

/-- Add `ns.c` as the instance at `Fc = ∅` of `ns.Extra.c`. -/
private def addEmptyCounterpart (ns : Name) (c : Name) : CommandElabM Unit := do
  let src := extraNs ns ++ c
  let tgt := ns ++ c
  liftTermElabM do
    let env ← getEnv
    let some ci := env.find? src | throwError "empty_family: unknown declaration `{src}`"
    if env.contains tgt then
      throwError "empty_family: `{tgt}` is already declared"
    let us := ci.levelParams.map mkLevelParam
    let (ty, val) ← match ← extraIdx? ci.type with
      | none =>
        -- no family argument: an alias (its type may still mention declarations at `∅`)
        pure (ci.type, mkConst src us)
      | some k =>
        forallBoundedTelescope ci.type (some k) fun xs rest => do
          let .forallE _ fcTy body _ := rest
            | throwError "empty_family: `{src}` has no family binder at position {k}"
          let emp ← mkAppOptM ``EmptyCollection.emptyCollection #[fcTy, none]
          let ty ← mkForallFVars xs (body.instantiate1 emp)
          let val ← match ci with
            | .defnInfo d =>
              -- a definition: its body at `∅`, folded, so that it unfolds as the old one did
              mkLambdaFVars xs (← foldEmpty ns (d.value.beta (xs.push emp)) (strict := false))
            | _ => mkLambdaFVars xs (mkApp (mkAppN (mkConst src us) xs) emp)
          pure (ty, val)
    let ty ← foldEmpty ns (← instantiateMVars ty)
    let val ← instantiateMVars val
    if ← isProp ty then
      addDecl <| .thmDecl { name := tgt, levelParams := ci.levelParams, type := ty, value := val }
    else
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) val + 1)
      addDecl <| .defnDecl
        { name := tgt, levelParams := ci.levelParams, type := ty, value := val, hints,
          safety := .safe }
      if isNoncomputable (← getEnv) src then
        modifyEnv (addNoncomputable · tgt)
      else
        try compileDecl (logErrors := false) (.defnDecl
            { name := tgt, levelParams := ci.levelParams, type := ty, value := val, hints,
              safety := .safe })
        catch _ => modifyEnv (addNoncomputable · tgt)
    modifyEnv (emptyFamilyExt.addEntry · tgt)
    let st ← getReducibilityStatus src
    if st != .semireducible then
      setReducibilityStatus tgt st
    if let some doc ← findDocString? (← getEnv) src then
      addDocStringCore tgt doc
    if Meta.isInstanceCore (← getEnv) src then
      addInstance tgt .global ((← getInstancePriority? src).getD 1000)

/-- `empty_family c₁ … cₖ` adds, in order, each `cᵢ` as the instance at the empty family of the
general declaration `Extra.cᵢ` (names relative to the current namespace). -/
syntax (name := emptyFamilyCmd) "empty_family " (ppSpace ident)+ : command

@[command_elab emptyFamilyCmd]
private def elabEmptyFamily : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  for id in stx[1].getArgs do
    addEmptyCounterpart ns id.getId

end Meta

end QuantumQueryProblems.FourCycle.Subgraph
