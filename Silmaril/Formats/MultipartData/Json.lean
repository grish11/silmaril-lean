module

public import Silmaril.Formats.MultipartData.Defs
public meta import Silmaril.Formats.MultipartData.Defs
public meta import Silmaril.Formats.Json.Raw
public meta import Silmaril.Formats.Json.Thms
public meta import Silmaril.Formats.MultipartData.Emit
public meta import Lean.ToExpr

/-! # Inline JSON data declarations

```
public import Silmaril.Formats.MultipartData.Json

json_data literalName := r#"[0,1,2,{"hello":[0,1,2,3,4,5,6,7]}]"# exposing [3, "hello", 5]
```

This defines `literalName`, `literalName_3_hello_5`, and `literalName_3_hello_5.path`.
The input is a Lean string literal containing one document for `Silmaril.Formats.Json.parse?`
with its `.rfc8259` dialect. Values retain its decimal representation, object order, and
UTF-16 code units. Duplicate decoded keys fail validation throughout the document.

Selectors are zero-based `num` for indices, Lean `str` for Unicode keys, or
`utf16[0xd800, ...]` for exact code units. An empty selector `[]` emits an alias with suffix
`__root`. The ordinary Lean namespace and `_root_.` rules apply to the declaration identifier.
Simple ASCII letter/digit keys use readable suffixes. Other keys use `__k` followed by four
hex digits per UTF-16 unit. All output names are checked before adding declarations.
-/

public meta section
namespace Silmaril.Formats.MultipartData

open Lean Elab Command

private def keySuffix (key : Json.Units) : String :=
  let chars := key.map fun u => Char.ofNat u.toNat
  if (chars.head?.any Char.isAlpha) && chars.all Char.isAlphanum then
    "_" ++ String.ofList chars
  else
    let hex := key.flatMap fun u => (List.range 4).map fun i =>
      let digit := u.toNat / 16 ^ (3 - i) % 16
      Char.ofNat (if digit < 10 then 48 + digit else 87 + digit)
    "__k" ++ String.ofList hex

private def pathSuffix : Path → String
  | [] => "__root"
  | steps => String.join <| steps.map fun
    | .index i => "_" ++ toString i
    | .key k => keySuffix k

private def withSuffix (name : Name) (suffix : String) : Name :=
  let view := extractMacroScopes name
  match view.name with
  | .str ns last => { view with name := .str ns (last ++ suffix) }.review
  | _ => name

private def valueType : Expr := mkConst ``Value
private def unitsType : Expr := mkConst ``Json.Units

private def unitsExpr (units : Json.Units) : Expr :=
  Emit.listExpr (mkConst ``UInt16) (units.toArray.map toExpr)

private def scalarExpr : Json.Scalar Json.Decimal → Expr
  | none => mkApp (mkConst ``Option.none [0]) atomType
  | some atom => mkApp2 (mkConst ``Option.some [0]) atomType <| match atom with
    | .bool b => mkApp2 (mkConst ``Json.Atom.bool) decimalType (toExpr b)
    | .string s => mkApp2 (mkConst ``Json.Atom.string) decimalType (unitsExpr s)
    | .number d => mkApp2 (mkConst ``Json.Atom.number) decimalType
        (mkApp3 (mkConst ``Json.Decimal.mk) (toExpr d.negative) (mkNatLit d.coefficient)
          (toExpr d.exponent))
where
  decimalType := mkConst ``Json.Decimal
  atomType := mkApp (mkConst ``Json.Atom) decimalType

private partial def valueExpr (value : Value) : Expr :=
  let scalarType := mkApp (mkConst ``Json.Scalar) (mkConst ``Json.Decimal)
  match value with
  | .scalar s => mkApp3 (mkConst ``RawSyn.scalar [0, 0]) unitsType scalarType (scalarExpr s)
  | .list xs => mkApp3 (mkConst ``KeyedRawJson.listOf [0, 0]) unitsType scalarType
      (Emit.listExpr valueType (xs.toList.toArray.map valueExpr))
  | .map xs =>
    let pairType := mkApp2 (mkConst ``Prod [0, 0]) unitsType valueType
    let entries := xs.toEntries.toArray.map fun (k, v) =>
      mkApp4 (mkConst ``Prod.mk [0, 0]) unitsType valueType (unitsExpr k) (valueExpr v)
    mkApp3 (mkConst ``KeyedRawJson.mapOf [0, 0]) unitsType scalarType
      (Emit.listExpr pairType entries)

private def pathExpr (path : Path) : Expr :=
  Emit.listExpr (mkApp (mkConst ``KeyedJsonStep [0]) unitsType) (path.toArray.map fun
    | .index i => mkApp2 (mkConst ``KeyedJsonStep.index [0]) unitsType (mkNatLit i)
    | .key k => mkApp2 (mkConst ``KeyedJsonStep.key [0]) unitsType (unitsExpr k))

/-- Emit a validated JSON plan. Each selected value also exports its exact path. -/
def emitJson (root : Name) (plan : Plan) : CommandElabM Unit := do
  let mut defs : Array Emit.Definition := #[⟨root, valueType, valueExpr plan.root⟩]
  for part in plan.parts do
    let name := withSuffix root (pathSuffix part.path)
    let value := if part.path.isEmpty then mkConst root else valueExpr part.value
    defs := defs.push ⟨name, valueType, value⟩
    defs := defs.push ⟨name ++ `path, mkConst ``Path, pathExpr part.path⟩
  Emit.definitions defs

declare_syntax_cat multipartStep
syntax num : multipartStep
syntax str : multipartStep
syntax "utf16[" num,* "]" : multipartStep
syntax multipartPath := "[" multipartStep,* "]"

private def elabPath (path : TSyntax `Silmaril.Formats.MultipartData.multipartPath) : CommandElabM Path := do
  let `(multipartPath| [$steps,*]) := path | throwUnsupportedSyntax
  steps.getElems.toList.mapM fun
    | `(multipartStep| $i:num) => pure (.index i.getNat)
    | `(multipartStep| $key:str) => pure (.key (Json.stringUnits key.getString))
    | `(multipartStep| utf16[$units,*]) => do
      let key ← units.getElems.toList.mapM fun (u : TSyntax `num) => do
        let n := u.getNat
        unless n < 65536 do throwErrorAt u "expected a UTF-16 code unit (0–65535)"
        pure (UInt16.ofNat n)
      pure (.key key)
    | _ => throwUnsupportedSyntax

syntax (name := jsonData) "json_data " ident " := " str (&" exposing " multipartPath,+)? : command

@[command_elab jsonData] def elabJsonData : CommandElab := fun stx => do
  let `(json_data $id:ident := $text:str $[exposing $paths,*]?) := stx | throwUnsupportedSyntax
  let (root, _) ← mkDeclName (← getCurrNamespace) { visibility := .public } id.getId
  let some value := Json.parse? ⟨text.getString.toUTF8⟩
    | throwErrorAt text "json_data: expected a complete RFC JSON document"
  let selectors ← paths.toList.flatMap (fun p => p.getElems.toList) |>.mapM elabPath
  match validate value selectors with
  | .ok plan => emitJson root plan
  | .error .duplicateKeys => throwErrorAt text "json_data: duplicate object keys"
  | .error (.missingPath path) => throwError "json_data: no value at path {repr path}"

end Silmaril.Formats.MultipartData
