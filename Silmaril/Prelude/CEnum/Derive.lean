module

public import Silmaril.Prelude.CEnum.Defs
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Constructions.CasesOn
public meta import Lean.Meta.Instances

/-! # Derive a C discriminant from an explicit constructor table -/

public meta section

open Lean Meta

namespace Silmaril.CEnum.Derive

syntax enumEntry := ident " = " "-"? num
syntax (name := c_enum) "c_enum " ident " (" enumEntry,+ ")" : attr

private def bounds (kind : Name) : CoreM (Int × Int) := do
  let kinds := [true, false].flatMap fun signed => [8, 16, 32, 64].map (signed, ·)
  for (signed, bits) in kinds do
    if kind == Name.mkSimple ((if signed then "Int" else "UInt") ++ toString bits) then
      let limit : Int := 2 ^ (if signed then bits - 1 else bits)
      return (if signed then -limit else 0, limit)
  throwError "expected Int8/16/32/64 or UInt8/16/32/64"

private def codes (stx : Syntax) (ctors : List Name) : CoreM (Name × Array Int) := do
  let kind ← resolveGlobalConstNoOverload stx[1]
  let (lo, hi) ← bounds kind
  let mut table : List (Name × Int) := []
  for entry in stx[3].getSepArgs do
    let ctor := entry[0].getId
    unless ctors.contains ctor do throwErrorAt entry "unknown constructor '{ctor}'"
    if table.any (·.1 == ctor) then throwErrorAt entry "duplicate constructor '{ctor}'"
    let some n := entry[3].isNatLit? | throwErrorAt entry "expected an integer literal"
    let value : Int := if entry[2].isNone then n else -(n : Int)
    unless lo ≤ value && value < hi do throwErrorAt entry "code {value} out of range for {kind}"
    if table.any (·.2 == value) then throwErrorAt entry "duplicate enum code {value}"
    table := (ctor, value) :: table
  let ordered ← ctors.mapM fun ctor => do
    let some (_, value) := table.find? (·.1 == ctor) | throwError "missing code for '{ctor}'"
    return value
  return (kind, ordered.toArray)

private def install (name : Name) (value : Expr) (params : Array Expr := #[])
    (levels : List Name := []) : MetaM Unit := do
  let type ← inferType value
  if (← synthInstance? type).isSome then throwError "already has an instance of {type}"
  let value ← mkLambdaFVars params value
  addAndCompile (.defnDecl { name, type := ← inferType value, value, levelParams := levels,
                             safety := .safe, hints := .abbrev })
  registerInstance name .global 1000
  setReducibleAttribute name

/-- Generate one nullary constructor per source constructor, with no payload parameters. -/
private def tagType (name : Name) (ctors : List Name) : MetaM Unit := do
  let tag : InductiveType := {
    name, type := mkSort 1
    ctors := ctors.map fun c => { name := name ++ c, type := mkConst name } }
  addDecl (.inductDecl [] 0 [tag] false)
  mkCasesOn name
  compileDecls #[name]

private def casesFn (name : Name) (result : Expr) (branches : Array Expr) : MetaM Expr := do
  let ty := mkConst name
  let motive := mkLambda `tag .default ty result
  withLocalDeclD `tag ty fun t => do
    let body := mkAppN (mkConst (mkCasesOnName name) [1]) (#[motive, t] ++ branches)
    mkLambdaFVars #[t] body

/-- Each branch of the finite round trip is checked by kernel reduction. -/
private def tableInstance (name kind : Name) (tags : List Expr) (values : Array Int) :
    MetaM Unit := do
  let ty := mkConst name
  let nums := values.map fun v => mkApp (mkConst (kind ++ `ofInt)) (toExpr v)
  let encode ← casesFn name (mkConst kind) nums
  let table ← mkAppM ``ofList #[encode, ← mkListLit ty tags]
  let law := (← inferType table).bindingDomain!
  let motive := mkLambda `t .default ty law.bindingBody!
  let branches ← tags.toArray.mapM fun c => do mkEqRefl (← mkAppM ``some #[c])
  let proof ← withLocalDeclD `t ty fun t => do
    let body := mkAppN (mkConst (mkCasesOnName name) [0]) (#[motive, t] ++ branches)
    mkLambdaFVars #[t] body
  install (name ++ `instCEnum) (mkApp table proof)
  install (name ++ `instCoeCode) (← mkAppM ``Coe.mk #[encode])
  let rank ← mkAppOptM ``CLayout.HasType.ty #[some (mkConst kind), none]
  install (name ++ `instHasType) (mkApp2 (mkConst ``CLayout.HasType.mk) ty rank)

/-- Ignore constructor fields, including dependent and implicit fields. -/
private def payloadInstance (ind : InductiveVal) (tag : Name) (tags : List Expr) :
    MetaM Unit := do
  let levels := ind.levelParams.map Level.param
  forallBoundedTelescope ind.type ind.numParams fun params _ => do
    let ty := mkAppN (mkConst ind.name levels) params
    let motive := mkLambda `x .default ty (mkConst tag)
    let branches ← (ind.ctors.zip tags).mapM fun (c, t) => do
      let ctor := mkAppN (mkConst c levels) params
      forallTelescope (← inferType ctor) fun fields _ => mkLambdaFVars fields t
    let project ← withLocalDeclD `x ty fun x => do
      let body := mkAppN (mkConst (mkCasesOnName ind.name) (1 :: levels))
        (params ++ #[motive, x] ++ branches.toArray)
      mkLambdaFVars #[x] body
    let inst ← mkAppM ``pullback #[mkConst (tag ++ `instCEnum), project]
    install (ind.name ++ `instCEnum) inst params ind.levelParams
    install (ind.name ++ `instCoeTag) (← mkAppM ``CoeOut.mk #[project]) params ind.levelParams

private def generate (name : Name) (stx : Syntax) : MetaM Unit := do
  let ind ← getConstInfoInduct name
  if ind.numIndices != 0 || ind.all.length != 1 || ind.ctors.isEmpty then
    throwError "expected a nonempty, non-indexed, single inductive type"
  let ctors := ind.ctors.map fun c => Name.mkSimple c.getString!
  let (kind, values) ← codes stx ctors
  let payload := ind.numParams != 0 || (← ind.ctors.anyM fun c => return (← getConstInfoCtor c).numFields != 0)
  let tag := if payload then name ++ `Tag else name
  if payload then tagType tag ctors
  let tags := (← getConstInfoInduct tag).ctors.map (mkConst ·)
  tableInstance tag kind tags values
  if payload then payloadInstance ind tag tags

initialize registerBuiltinAttribute {
  name := `c_enum
  descr := "derive a closed C tag and its explicit integer codes"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    unless kind == .global do throwError "c_enum must be global"
    let saved ← Core.saveState
    try
      withExporting (isExporting := !isPrivateName name) <| MetaM.run' <| generate name stx
    catch e =>
      saved.restore
      throw e
}

end Silmaril.CEnum.Derive
