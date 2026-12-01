module

public meta import Lean.Elab.Command

/-! # Emitting multipart data declarations

Frontends supply closed types and values. The emitter checks declaration names as a batch
and submits definitions to Lean in the supplied order. `listExpr` is available for codecs
that need ordered constructor chunks.
-/

public meta section
namespace Silmaril.Formats.MultipartData.Emit

open Lean Elab Command

structure Definition where
  name : Name
  type : Expr
  value : Expr

/-- Emit public, transparent definitions. Every body is checked by Lean's kernel. -/
def definitions (defs : Array Definition) : CommandElabM Unit := do
  let mut names : NameSet := {}
  for d in defs do
    if names.contains d.name then
      throwError "multipart data: generated declaration name `{d.name}` is repeated"
    checkNotAlreadyDeclared d.name
    checkIfShadowingStructureField d.name
    names := names.insert d.name
  liftCoreM <| withExporting <| withOptions (Elab.async.set · false) do
    for d in defs do
      addAndCompile <| .defnDecl
        { name := d.name, levelParams := [], type := d.type, value := d.value
          hints := .regular 0, safety := .safe }
      enableRealizationsForConst d.name

/-- A balanced expression over `List.append` for elements in `Type`, with at most 16 cons cells per leaf.
The result is an ordinary `List` when reduced. -/
partial def listExpr (elemType : Expr) (elems : Array Expr) : Expr :=
  build 0 elems.size
where
  build (start count : Nat) : Expr :=
    if count ≤ 16 then
      (elems.extract start (start + count)).foldr
        (fun e tail => mkApp3 (mkConst ``List.cons [0]) elemType e tail)
        (mkApp (mkConst ``List.nil [0]) elemType)
    else
      let left := count / 2
      mkApp3 (mkConst ``List.append [0]) elemType
        (build start left) (build (start + left) (count - left))

end Silmaril.Formats.MultipartData.Emit
