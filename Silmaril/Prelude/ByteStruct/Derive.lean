module

public import Silmaril.Prelude.ByteStruct.Codec.Thms
public import Silmaril.Prelude.StructLayout.Thms
public import Silmaril.Prelude.CLayout.Thms
public import Silmaril.Prelude.Blob.Length.Defs
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Instances

public meta section

open Lean Meta Elab

namespace Silmaril.ByteStruct.Derive

syntax byteStructOption := &"packed" <|> &"dynamic" <|> (&"layout" "=" term:max)
syntax (name := bytestruct) "bytestruct" (ppSpace byteStructOption)* : attr
syntax (name := c_struct) "c_struct" (ppSpace byteStructOption)* : attr

private structure Options where
  dynamic : Bool := false
  packed : Bool := false
  layout? : Option Term := none

private def options (stx : Syntax) : CoreM Options := do
  let mut opts : Options := {}
  for arg in stx[1].getArgs do
    match arg with
    | `(byteStructOption| dynamic) =>
      if opts.dynamic then throwErrorAt arg "duplicate dynamic option"
      opts := { opts with dynamic := true }
    | `(byteStructOption| packed) =>
      if opts.packed then throwErrorAt arg "duplicate packed option"
      opts := { opts with packed := true }
    | `(byteStructOption| layout = $layout:term) =>
      if opts.layout?.isSome then throwErrorAt arg "duplicate layout option"
      opts := { opts with layout? := some layout }
    | _ => throwErrorAt arg "invalid byte structure option"
  return opts

private structure Field where
  name : Name
  type : Expr
  get : Expr

private structure Record where
  name : Name
  levels : List Name
  params : Array Expr
  type : Expr
  fields : Array Field

private def withRecord (name : Name) (k : Record → TermElabM Unit) : TermElabM Unit := do
  let env ← getEnv
  let some info := getStructureInfo? env name
    | throwError "expected a structure, got '{name}'"
  let ind ← getConstInfoInduct name
  if ind.isRec then throwError "recursive byte structure '{name}'"
  let ctor := getStructureCtor env name
  let levels := ind.levelParams.map Level.param
  forallBoundedTelescope ctor.type ctor.numParams fun params _ => do
    let type := mkAppN (mkConst name levels) params
    let fields ← withLocalDeclD `self type fun self => do
      let mut fields := #[]
      for i in [:info.fieldNames.size] do
        let field := info.fieldNames[i]!
        let some proj := info.getProjFn? i | throwError "missing projection for '{field}'"
        let get := mkAppN (mkConst proj levels) params
        let ty ← inferType (mkApp get self)
        if ty.containsFVar self.fvarId! then
          throwError "'{name ++ field}' depends on an earlier field"
        if ← isProp ty then throwError "'{name ++ field}' is a proof field"
        fields := fields.push { name := field, type := ty, get := get : Field }
      return fields
    k { name, levels := ind.levelParams, params, type, fields }

/-- Close generated declarations over the structure parameters and the field providers. -/
private def emit (r : Record) (suffix : Name) (body : Expr) (instanceDecl := false)
    : MetaM Expr := do
  let name := r.name ++ suffix
  if (← getEnv).contains name then throwError "byte structure name '{name}' already exists"
  let value ← mkLambdaFVars r.params body
  let type ← inferType value
  if ← isProp type then
    addDecl (.thmDecl { name, type, value, levelParams := r.levels })
  else
    withExporting (isExporting := !isPrivateName name) do
      addAndCompile (.defnDecl { name, type, value, levelParams := r.levels,
                                 safety := .safe, hints := .abbrev })
  if instanceDecl then registerInstance name .global 1000
  return mkAppN (mkConst name (r.levels.map Level.param)) r.params

/-- Only unresolved requirements involving parameters become instance binders.
Concrete missing providers are errors at the original declaration. -/
private def require (r : Record) (reqs : List (Field × MetaM Expr))
    (k : Record → MetaM Unit) : MetaM Unit := do
  match reqs with
  | [] => k r
  | (f, mkType) :: rest =>
    let ty ← mkType
    if (← synthInstance? ty).isSome then
      require r rest k
    else if ty.hasFVar then
      withLocalDecl `inst .instImplicit ty fun inst =>
        require { r with params := r.params.push inst } rest k
    else
      throwError "'{r.name ++ f.name}' requires {ty}"

private def provider (cls : Name) (f : Field) : MetaM Expr :=
  mkAppOptM cls #[some f.type, none]

private def needsDynamic (r : Record) : MetaM Bool := do
  for f in r.fields do
    if (← synthInstance? (← provider ``Blob.Sized f)).isNone &&
        (← synthInstance? (← provider ``Blob.DynSized f)).isSome then
      return true
  return false

private def field (f : Field) (dynamic packed : Bool) (profile : Expr) : MetaM Expr := do
  let (align, pos) ← if packed then pure (mkNatLit 1, mkConst ``Nat.zero_lt_one) else do
    let inst ← synthInstance (← mkAppM ``Alignment #[profile, f.type])
    pure (mkProj ``Alignment 0 inst, mkProj ``Alignment 1 inst)
  let ctor := if dynamic then ``StructLayout.Field.dynamic else ``StructLayout.Field.fixed
  mkAppM ctor #[mkStrLit f.name.toString, f.get, align, pos]

private def makeLayout (r : Record) (dynamic : Bool) (fields : Array Expr) : MetaM Expr := do
  let mode := mkConst (if dynamic then ``StructLayout.Mode.dynamic else ``StructLayout.Mode.fixed)
  let ty ← mkAppM ``StructLayout.Field #[r.type, mode]
  mkAppM ``StructLayout.Schema.mk #[← mkListLit ty fields.toList, mkConst ``Bool.true]

open StructLayout (Schema)

/-- Prefer the full relation unless the fields have singleton images and the
outer gaps are provably empty. Packing changes placement, never the field images. -/
private def install (r : Record) (suffix : Name) (dynamic packed : Bool)
    (profile : Expr) (fields : Array Expr) : MetaM Unit := do
  let base ← makeLayout r dynamic fields
  let body ← if packed then mkAppM ``Schema.packed #[base] else pure base
  let layout ← emit r suffix body
  let single ← r.fields.allM fun f => return (← synthInstance? (← provider ``Blob.Bytes f)).isSome
  let mut noPad? := none
  if !dynamic && single then
    if packed then
      noPad? := some (← mkAppM ``Schema.packed_padding #[base, mkConst ``Unit.unit])
    else
      let padding ← mkAppM ``ABI.Plan.padding
        #[← mkAppM ``Schema.plan #[layout], ← mkAppM ``Schema.tailPad #[layout]]
      let nil ← mkListLit (mkConst ``Span) []
      if ← isDefEq padding nil then noPad? := some (← mkEqRefl nil)
  let canonical := single && (packed || noPad?.isSome)
  let add := fun name fn => do discard <| emit r name (← mkAppM fn #[layout]) true
  add `instImage (if canonical then ``Schema.image else ``Schema.fullImage)
  if canonical then add `instBytes ``Schema.bytes
  else add `instRepresentative ``Schema.representative
  if dynamic then
    add `instDynSized (if canonical then ``Schema.dynSized else ``Schema.fullDynSized)
    add `instDynamicStruct (if canonical then ``Schema.canonicalDynamicStruct else ``Schema.fullDynamicStruct)
  else
    add `instSized (if canonical then ``Schema.sized else ``Schema.fullSized)
    add `instStaticStruct (if canonical then ``Schema.canonicalStruct else ``Schema.fullStruct)
    if let some h := noPad? then
      discard <| emit r `instPackedStruct (← mkAppM ``Schema.packedStruct #[layout, h]) true
  let align ← mkAppM ``Schema.alignment #[layout]
  let pos ← mkAppM ``Schema.alignment_pos #[layout]
  let inst ← mkAppOptM ``Alignment.mk #[none, some profile, some r.type, some align, some pos]
  discard <| emit r `instAlignment inst true

private def withABI (r : Record) (k : Record → Expr → MetaM Unit) : MetaM Unit :=
  withLocalDecl `A .implicit (mkSort 1) fun a =>
    withLocalDeclD `abi a fun abi => do
      let aligned ← mkAppM ``ABI.Aligned #[abi, mkConst ``ScalarABI.CScalar]
      withLocalDecl `inst .instImplicit aligned fun inst =>
        k { r with params := r.params ++ #[a, abi, inst] } abi

private def cRecord (r : Record) (packed : Bool) (profile : Expr) : MetaM Unit := do
  let ids := mkConst ``ScalarABI.CScalar
  let n := mkNatLit r.fields.size
  let tags ← r.fields.mapM fun f => mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
  let members ← mkAppM ``List.get #[← mkListLit (mkApp (mkConst ``CLayout.Ty) ids) tags.toList]
  let ctor ← mkAppOptM ``CLayout.Record.mk #[some ids, some n]
  let record ← emit r `record
    (← mkAppM' ctor #[mkConst ``CLayout.Kind.struct, toExpr packed, members])
  let ty ← mkAppM ``CLayout.Record.ty #[record]
  discard <| emit r `instHasType (← mkAppOptM ``CLayout.HasType.mk #[some r.type, some ty]) true
  withABI r fun r abi => do
    let layout ← mkAppOptM ``CLayout.Record.layout #[none, none, none, some record, some abi, none]
    discard <| emit r `layout layout
  let layout ← mkAppOptM ``CLayout.Record.layout #[none, none, none, some record, some profile, none]
  discard <| emit r `defaultLayout layout

private def cSize (profile : Expr) (f : Field) : MetaM Expr := do
  let tag ← mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
  mkAppM ``ABI.size #[profile, tag]

private def width (f : Field) : MetaM Expr :=
  mkAppOptM ``Blob.width #[some f.type, none, none]

private def cField (profile : Expr) (f : Field) (proof : Expr) : MetaM Expr := do
  let tag ← mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
  mkAppM ``StructLayout.Field.abi #[mkStrLit f.name.toString, f.get, profile, tag, proof]

/-- One equality of ordered width lists suffices for the entire alternate schema. -/
private def alternate (r : Record) (packed : Bool) : MetaM Unit := withABI r fun r abi => do
  let widths ← mkListLit (mkConst ``Nat) (← r.fields.toList.mapM width)
  let sizes ← mkListLit (mkConst ``Nat) (← r.fields.toList.mapM (cSize abi))
  withLocalDeclD `widths (← mkEq widths sizes) fun h => do
    let mut proof := h
    let mut fields := #[]
    for f in r.fields do
      let pair ← mkAppM ``List.cons.inj #[proof]
      fields := fields.push (← cField abi f (← mkAppM ``And.left #[pair]))
      proof ← mkAppM ``And.right #[pair]
    let layout ← makeLayout r false fields
    let layout ← if packed then mkAppM ``StructLayout.Schema.packed #[layout] else pure layout
    discard <| emit { r with params := r.params.push h } `byteLayoutAt layout

private def cDefault (r : Record) (packed : Bool) (profile : Expr) : MetaM Unit := do
  let mut reqs := []
  for f in r.fields do
    let n ← cSize profile f
    unless ← isDefEq (← width f) n do
      reqs := (f, mkAppM ``Blob.HasWidth #[f.type, n]) :: reqs
  require r reqs.reverse fun r => do
    let fields ← r.fields.mapM fun f => do
      let w ← width f
      let n ← cSize profile f
      let proof ← if ← isDefEq w n then mkEqRefl w else do
        let inst ← synthInstance (← mkAppM ``Blob.HasWidth #[f.type, n])
        pure (mkProj ``Blob.HasWidth 0 inst)
      cField profile f proof
    install r `byteLayout false packed profile fields

private def deriveBytes (r : Record) (c : Bool) (opts : Options) (profile : Expr) : MetaM Unit := do
  let fs := r.fields.toList
  require r (fs.map fun f => (f, mkAppM ``Blob.Image #[f.type])) fun r => do
    let dynamic := opts.dynamic || (← needsDynamic r)
    if c && dynamic then throwError "C records require fixed-width fields"
    let size := if dynamic then ``Blob.DynSized else ``Blob.Sized
    let mut reqs := []
    for f in fs do
      let rep ← provider ``StructLayout.Representative f
      let rep := if opts.packed && f.type.hasFVar && (← synthInstance? rep).isNone
        then provider ``Blob.Bytes f else pure rep
      reqs := reqs ++ [(f, provider size f), (f, rep)]
      if !c && !opts.packed then reqs := reqs ++ [(f, mkAppM ``Alignment #[profile, f.type])]
    require r reqs fun r => do
      if c then
        alternate r opts.packed
        cDefault r opts.packed profile
      else
        let fields ← r.fields.mapM fun f => field f dynamic opts.packed profile
        install r `layout dynamic opts.packed profile fields

private def derive (c : Bool) (name : Name) (stx : Syntax) (kind : AttributeKind) : CoreM Unit := do
  unless kind == .global do throwError "byte structure attributes must be global"
  let opts ← options stx
  if c && opts.dynamic then throwError "C records require fixed-width fields"
  MetaM.run' <| Term.TermElabM.run' <| withRecord name fun r => do
    let profile ← match opts.layout? with
      | none => pure (mkConst ``ScalarABI.Target.x86_64SysV)
      | some layout => do
        let p ← Term.elabTerm layout none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
    for i in List.finRange r.fields.size do
      discard <| emit { r with params := #[], levels := [] } (`field ++ r.fields[i].name) (toExpr i)
    if c then
      require r (r.fields.toList.map fun f => (f, mkAppM ``CLayout.HasType #[f.type])) fun r => do
        cRecord r opts.packed profile
        deriveBytes r c opts profile
    else
      deriveBytes r c opts profile

initialize registerBuiltinAttribute {
  name := `bytestruct
  descr := "derive a byte structure in declaration order"
  applicationTime := .afterCompilation
  add := derive false
}

initialize registerBuiltinAttribute {
  name := `c_struct
  descr := "derive a C byte structure in declaration order"
  applicationTime := .afterCompilation
  add := derive true
}

end Silmaril.ByteStruct.Derive
