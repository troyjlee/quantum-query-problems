import Lean

/-!
# Translating proofs from the interaction count to the non-product count

Milestone E6a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`: a command that copies a proof
written under `Quadratic.InteractionBound` (the count of the interaction indicator
`Aᵢⱼ = CondBern.Interact`) into the same proof under `Quadratic.PivotBound` (the count of the
non-product indicator `Nᵢⱼ = Quadratic.NonProd`), with the kernel checking every copy. This file is
pure metaprogramming and knows nothing of the two counts: `Subgraph.EndpointCalculus` gives it the
dictionary and the list of declarations to translate.

**Why.** Every bound of S3–S8 on the path to `queryBoundD_closing` takes `InteractionBound` (or
`StarHyp` and `ForestHyp`, which contain it) and reads the count only through the fields of the
structure and six leaf lemmas, whose proofs look at `Aᵢⱼ` itself ((13), the first step of (16),
(14), (4.18) in norm form, S3's (7) and the symmetry `Aᵢⱼ = Aⱼᵢ`). E3 proved the first five again
with `Nᵢⱼ`, and `Subgraph.EndpointCalculus` the sixth. Every other proof
on the path is then valid, word for word, with `Nᵢⱼ` in place of `Aᵢⱼ`; this command makes that
copy at the level of the elaborated proof term, so that each statement has one proof for both
indicators (the original one), and no proof is duplicated in the source.

**The dictionary** (`pivot_map src => tgt`) pairs a source constant with its counterpart. The
**translation** of an expression replaces every source constant by its counterpart, and every
primitive projection `Expr.proj S k e` of a source structure `S` by the projection of the same
index of the counterpart structure. `pivot_map` checks each entry:
* the counterpart's type is the translation of the source's type, up to the order of the binders
  (see the adapters below); for a source with universe parameters and a counterpart with none, at
  universe `0`, and the translation then accepts the source only at universe `0`, through an
  adapter too (`tgtLevels` runs on both branches of `translate`);
* for a structure, the counterpart is a structure with the same number of parameters and fields;
  the constructor and the `k`-th projection of the source are entered against the constructor and
  the `k`-th projection of the counterpart, each with the same check on its type, so that the
  counterpart's fields are exactly the translated fields of the source (their names may differ);
  the eliminators `rec`, `recOn` and `casesOn` are entered when their types match in the same way.

**Adapters.** A hand-written counterpart may list its implicit and instance binders in another
order than the translated source (a `variable` declared in another order). Then the entry stores
an adapter: the closed term `fun xs => tgt ms` of exactly the translated type, whose explicit
binders `xs` are matched in order with the explicit binders of `tgt`, and whose other arguments
`ms` are found by unification (instances by synthesis). The translation replaces the source by
the adapter. It is built only for theorems.

**The translation of a theorem** (`pivot_translate src₁ … srcₖ`) adds, for each `src`, the
theorem `src_pivot` (the last component of the name gains `_pivot`; a private `src` gives a private
`src_pivot` of the current module), whose type and proof are the translations of those of `src`,
and enters `src ↦ src_pivot`. Before the kernel check it fails if a constant of the translated type
or proof that is not in the dictionary mentions a source in its type: a consumer on the path that
is not translated yet (translate them in dependency order). Then the kernel checks the new theorem:
the command never trusts its own output. The docstring of the new theorem is a first paragraph
naming `src` and saying how it was made, then the docstring of `src` under the heading
"Documentation of the source", unchanged: that text describes `src` (it may name, for example,
`InteractionBound` or `ForestHyp`), and the hypotheses of the new theorem are those of its type,
with every source replaced by its counterpart.

So a translated statement is, symbol for symbol, the statement of its source with every source
constant replaced by its counterpart; `#pivot_dict` lists the entries.
-/

namespace QuantumQueryProblems.FourCycle.PivotTranslate

open Lean Meta Elab Command

/-- An entry of the dictionary: a source constant, its counterpart, whether the source was
translated by `pivot_translate` (rather than paired by `pivot_map`), and the adapter, if the
counterpart's binders come in another order. -/
structure Entry where
  /-- The source constant. -/
  src : Name
  /-- Its counterpart. -/
  tgt : Name
  /-- The counterpart was made by `pivot_translate`. -/
  translated : Bool := false
  /-- A closed term of the translated type of `src` applying `tgt`, if the binders differ. -/
  adapter : Option Expr := none
  deriving Inhabited

/-- The dictionary, shared by every module importing this one. -/
initialize pivotExt : SimplePersistentEnvExtension Entry (NameMap Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.src e
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m e => m.insert e.src e) m) {} }

/-- The current dictionary. -/
def dict (env : Environment) : NameMap Entry := pivotExt.getState env

/-- The universe levels of the counterpart at a use `c.{us}` of the source: the same levels when
the numbers of parameters agree, none when the counterpart has none and `us` are all `0`. -/
private def tgtLevels (src tgt : Name) (us : List Level) : MetaM (List Level) := do
  let ci ← getConstInfo tgt
  if ci.levelParams.length == us.length then
    return us
  if ci.levelParams.isEmpty && us.all (· == Level.zero) then
    return []
  throwError "pivot_translate: `{src}` is used at universes {us}, but its counterpart `{tgt}` \
    has universe parameters {ci.levelParams}"

/-- **The translation** of `e` by the dictionary `d`. -/
def translate (d : NameMap Entry) (e : Expr) : MetaM Expr :=
  Core.transform e
    (pre := fun e => do
      match e with
      | .const n us =>
        match d.find? n with
        | none => return .continue
        | some ent =>
          -- The universe levels are checked on both branches: an adapter is built at universe
          -- `0` for a counterpart without universe parameters, so `tgtLevels` accepts the source
          -- there only at universe `0`.
          let ls ← tgtLevels n ent.tgt us
          match ent.adapter with
          | some a => return .done a
          | none => return .done (.const ent.tgt ls)
      | .proj s k x =>
        match d.find? s with
        | some ent => return .continue (some (.proj ent.tgt k x))
        | none => return .continue
      | _ => return .continue)
    (post := fun e => return .done e.headBeta)

/-- The type of `c` with its universe parameters set to `0` when the counterpart `tgt` has none. -/
private def typeFor (c tgt : Name) : MetaM Expr := do
  let ci ← getConstInfo c
  let ct ← getConstInfo tgt
  if ci.levelParams.length != ct.levelParams.length && ct.levelParams.isEmpty then
    return ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => Level.zero)
  return ci.type

/-- **The adapter** of the theorem `tgt` to the type `ty`: `fun xs => tgt ms`, with the explicit
binders of `ty` matched in order with those of `tgt` and the other arguments of `tgt` found by
unification (instances by synthesis). -/
def mkAdapter (ty : Expr) (tgt : Name) : MetaM Expr := do
  let ci ← getConstInfo tgt
  unless ci.levelParams.isEmpty do
    throwError "pivot_map: an adapter to `{tgt}` needs a counterpart without universe parameters"
  forallTelescope ty fun xs body => do
    let (ms, bis, tbody) ← forallMetaTelescope ci.type
    let xsE ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    let msE := (ms.zip bis).filterMap fun (m, bi) => if bi.isExplicit then some m else none
    unless xsE.size == msE.size do
      throwError "pivot_map: `{tgt}` has {msE.size} explicit binders, the translated source \
        {xsE.size}"
    for (x, m) in xsE.zip msE do
      unless ← isDefEq m x do
        throwError "pivot_map: the explicit binder {x} : {← inferType x} does not match \
          `{tgt}`'s {← inferType m}"
    unless ← isDefEq tbody body do
      throwError "pivot_map: the conclusion of `{tgt}`{indentExpr tbody}\ndoes not match the \
        translated one{indentExpr body}"
    for (m, bi) in ms.zip bis do
      if bi.isInstImplicit then
        unless ← m.mvarId!.isAssigned do
          m.mvarId!.assign (← synthInstance (← inferType m))
    let v ← instantiateMVars (mkAppN (.const tgt []) ms)
    if v.hasExprMVar then
      throwError "pivot_map: some arguments of `{tgt}` are not determined{indentExpr v}"
    let a ← mkLambdaFVars xs v
    unless ← isDefEq (← inferType a) ty do
      throwError "pivot_map: the adapter to `{tgt}` has the wrong type"
    return a

/-- Enter `src ↦ tgt` after checking that the type of `tgt` is the translated type of `src`
(with an adapter for a theorem whose binders come in another order when `allowAdapter`). -/
private def addPair (src tgt : Name) (allowAdapter : Bool) : MetaM Unit := do
  let env ← getEnv
  if (dict env).contains src then
    throwError "pivot_map: `{src}` is already in the dictionary"
  let tyS ← translate (dict env) (← typeFor src tgt)
  let tyT := (← getConstInfo tgt).type
  if tyS == tyT then
    modifyEnv (pivotExt.addEntry · { src, tgt })
  else if allowAdapter && (← getConstInfo src).isTheorem then
    let a ← mkAdapter tyS tgt
    modifyEnv (pivotExt.addEntry · { src, tgt, adapter := some a })
  else
    throwError "pivot_map: the type of `{tgt}`{indentExpr tyT}\nis not the translated type of \
      `{src}`{indentExpr tyS}"

/-- Enter a source structure, with its constructor, projections and eliminators. -/
private def addStructPair (src tgt : Name) : MetaM Unit := do
  let env ← getEnv
  let some si := getStructureInfo? env src
    | throwError "pivot_map: `{src}` is not a structure"
  let some ti := getStructureInfo? env tgt
    | throwError "pivot_map: `{tgt}` is not a structure"
  let .inductInfo sv ← getConstInfo src | unreachable!
  let .inductInfo tv ← getConstInfo tgt | unreachable!
  unless sv.numParams == tv.numParams && si.fieldNames.size == ti.fieldNames.size do
    throwError "pivot_map: `{src}` and `{tgt}` differ in their numbers of parameters or fields"
  addPair src tgt false
  addPair (src ++ `mk) (tgt ++ `mk) false
  for (fs, ft) in si.fieldNames.zip ti.fieldNames do
    addPair (src ++ fs) (tgt ++ ft) false
  for e in [`rec, `recOn, `casesOn] do
    if env.contains (src ++ e) && env.contains (tgt ++ e) then
      try addPair (src ++ e) (tgt ++ e) false catch _ => pure ()

/-- Resolve a fully qualified name, private names of any imported module included. -/
private def resolveName (n : Name) : CoreM Name := do
  let env ← getEnv
  if env.contains n then return n
  for m in env.header.moduleNames do
    let p := Name.mkNum (`_private ++ m) 0 ++ n
    if env.contains p then return p
  throwError "pivot_translate: unknown constant `{n}`"

/-- `pivot_map src => tgt` enters the pair in the dictionary (fully qualified names; a private
`src` of an imported module is found by its name without the private prefix). -/
syntax (name := pivotMapCmd) "pivot_map " ident " => " ident : command

@[command_elab pivotMapCmd]
private def elabPivotMap : CommandElab := fun stx => do
  let src ← liftCoreM <| resolveName stx[1].getId
  let tgt ← liftCoreM <| resolveName stx[3].getId
  liftTermElabM do
    if (getStructureInfo? (← getEnv) src).isSome then
      addStructPair src tgt
    else
      addPair src tgt true

/-- The name of the translation of `src`. -/
private def pivotName (src : Name) : CoreM Name := do
  match privateToUserName? src with
  | some u => return mkPrivateName (← getEnv) (u.appendAfter "_pivot")
  | none => return src.appendAfter "_pivot"

/-- The constants of `e` outside the dictionary whose type mentions a source. -/
private def untranslated (d : NameMap Entry) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for c in e.getUsedConstants do
    if d.contains c then continue
    if let some ci := env.find? c then
      if ci.type.getUsedConstants.any d.contains then
        out := out.push c
  return out

/-- Translate the theorem `src` into `src_pivot` and enter the pair. -/
private def translateOne (ref : Syntax) (src : Name) : CommandElabM Unit := do
  let tgt ← liftCoreM <| pivotName src
  liftTermElabM do
    let env ← getEnv
    let d := dict env
    let .thmInfo ci ← getConstInfo src
      | throwError "pivot_translate: `{src}` is not a theorem"
    if env.contains tgt then
      throwError "pivot_translate: `{tgt}` is already declared"
    if d.contains src then
      throwError "pivot_translate: `{src}` is already in the dictionary"
    let ty ← translate d ci.type
    let val ← translate d ci.value
    let left := (← untranslated d ty) ++ (← untranslated d val)
    unless left.isEmpty do
      throwError "pivot_translate: the proof of `{src}` uses {left.toList.eraseDups}, which \
        mention a source of the dictionary and are not in it: translate them first"
    addDecl <| .thmDecl { name := tgt, levelParams := ci.levelParams, type := ty, value := val }
    modifyEnv (pivotExt.addEntry · { src, tgt, translated := true })
    let head := s!"**Translated** from `{privateToUserName src}` by `pivot_translate` \
      (`Quadratic.PivotTranslate`): the statement of that declaration with every source constant \
      of the dictionary (`#pivot_dict`) replaced by its counterpart, and its proof, translated \
      and checked by the kernel. The hypotheses are those of this declaration's type."
    let doc := match ← findDocString? (← getEnv) src with
      | some s => head ++ s!"\n\n**Documentation of the source** `{privateToUserName src}`, \
          unchanged (it describes the source, with the source's hypotheses):\n\n" ++ s
      | none => head
    addDocStringCore tgt doc
  addDeclarationRangesFromSyntax tgt ref

/-- `pivot_translate src₁ … srcₖ` translates the theorems `srcᵢ`, in order (fully qualified
names; a private `srcᵢ` of an imported module by its name without the private prefix). -/
syntax (name := pivotTranslateCmd) "pivot_translate " (ppSpace ident)+ : command

@[command_elab pivotTranslateCmd]
private def elabPivotTranslate : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let src ← liftCoreM <| resolveName id.getId
    translateOne id src

/-- `#pivot_dict` lists the dictionary: each source, its counterpart, and whether it was
translated (`translated`), paired with an adapter (`adapter`), or paired as it is (`paired`). -/
syntax (name := pivotDictCmd) "#pivot_dict" : command

@[command_elab pivotDictCmd]
private def elabPivotDict : CommandElab := fun _ => do
  let d := dict (← getEnv)
  let lines := d.toList.map fun (_, e) =>
    let how := if e.translated then "translated" else if e.adapter.isSome then "adapter"
      else "paired"
    s!"{privateToUserName e.src} ↦ {privateToUserName e.tgt} ({how})"
  logInfo m!"{lines.length} entries\n{"\n".intercalate (lines.toArray.qsort (· < ·)).toList}"

end QuantumQueryProblems.FourCycle.PivotTranslate
