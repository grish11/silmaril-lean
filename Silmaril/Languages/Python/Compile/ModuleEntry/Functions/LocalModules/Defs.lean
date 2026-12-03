module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Explicit local-module manifest

One source run uses a closed registry. Modules supply bounded literal exports.
Package inputs describe a namespace that is already initialized at consumer entry.
Importing a direct child publishes that module on its parent when reached.
The consumer performs no ambient search or package initializer execution. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules

open Source (Expr ImportName Module Name Scope Stmt)
open Core.Closure (LocalModule)
open Core.Module.Dictionary (Atom)

def flatName (name : Name) : Bool :=
  let start (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
  match name.toList with
  | [] => false
  | head :: tail => start head && tail.all (fun c => start c || ('0' ≤ c && c ≤ '9'))

def exportName (name : Name) : Bool :=
  flatName name && !name.startsWith "__"

def checkedPath : List Name → Bool
  | [name] => flatName name
  | [parent, child] => flatName parent && flatName child
  | _ => false

structure Input where
  name : Name
  origin : String
  source : Module

structure Entry where
  value : LocalModule
  package : Bool
  all : Option (List Name)

structure Manifest where
  private mk ::
  entries : List Entry

private def inputAssignment? : Stmt → Option (Name × Expr)
  | .assign name value | .assignTargets [.name name] value => some (name, value)
  | _ => none

private def wildcardName? : Expr → Option Name
  | .text points => do
    let characters ← points.mapM fun point =>
      if valid : isValidChar point then some (⟨point, valid⟩ : Char) else none
    let name := String.ofList characters
    if exportName name then some name else none
  | _ => none

private def wildcard? : Expr → Option (List Name)
  | .list_ items | .tuple items =>
    if items.length ≤ 32 then items.mapM wildcardName? else none
  | _ => none

private def inputExport? (assignment : Name × Expr) : Option (Name × Atom) := do
  if !exportName assignment.1 then none else
    return (assignment.1, ← Dictionary.atom? assignment.2)

private def inputEntry? (input : Input) (package : Bool) : Option Entry := do
  if input.origin.isEmpty || input.source.body.length > 32 then none else
    let assignments ← input.source.body.mapM inputAssignment?
    if !(assignments.map Prod.fst).Nodup then none else
      let exports ← (assignments.filter (·.1 != "__all__")).mapM inputExport?
      let all ← match assignments.lookup "__all__" with
        | none => some none
        | some source => if package then none else (wildcard? source).map some
      return ⟨⟨input.name, input.origin, exports⟩, package, all⟩

/-- Bound the closed registry and require every qualified entry to have a
declared parent package. Package inputs are literal namespace snapshots.
An exact list or tuple of export names supplies optional wildcard metadata. -/
def Manifest.check (inputs : List Input) (packages : List Input := []) : Option Manifest := do
  let parents := packages.map Input.name
  let names := inputs.map Input.name ++ parents
  if names.length > 32 || !names.Nodup || !parents.all flatName then none else
    let modules ← inputs.mapM fun input => do
      match input.name.splitOn "." with
      | [name] => if flatName name then inputEntry? input false else none
      | [parent, child] =>
        if parents.contains parent && flatName child then inputEntry? input false else none
      | _ => none
    let packages ← packages.mapM (inputEntry? · true)
    return ⟨packages ++ modules⟩

def Manifest.entry? (manifest : Manifest) (name : Name) : Option Entry :=
  manifest.entries.find? (·.value.name == name)

def Manifest.resolve (manifest : Manifest) (name : Name) : Option LocalModule :=
  (manifest.entry? name).map (·.value)

structure Reference where
  receiver : Name
  fields : List Name

inductive ReferenceTranslation (scope : Scope) : Expr → Reference → Prop where
  | name {receiver : Name} (ref : GlobalReference scope receiver) :
      ReferenceTranslation scope (.name receiver) ⟨receiver, []⟩
  | member {receiver field : Name} (ref : GlobalReference scope receiver)
      (exported : exportName field = true) :
      ReferenceTranslation scope (.attribute (.name receiver) field) ⟨receiver, [field]⟩
  | childMember {receiver child field : Name} (ref : GlobalReference scope receiver)
      (childName : exportName child = true) (exported : exportName field = true) :
      ReferenceTranslation scope (.attribute (.attribute (.name receiver) child) field)
        ⟨receiver, [child, field]⟩

def reference? (scope : Scope) (moduleNames : List Name) :
    (expr : Expr) → Option {ref // ReferenceTranslation scope expr ref}
  | .name receiver => do
    if !moduleNames.contains receiver then none else
      return ⟨_, .name (← globalReference? scope receiver)⟩
  | .attribute (.name receiver) field => do
    if !moduleNames.contains receiver then none else
      let ref ← globalReference? scope receiver
      if exported : exportName field then some ⟨_, .member ref exported⟩ else none
  | .attribute (.attribute (.name receiver) child) field => do
    if !moduleNames.contains receiver then none else
      let ref ← globalReference? scope receiver
      if childName : exportName child then
        if exported : exportName field then some ⟨_, .childMember ref childName exported⟩ else none
      else none
  | _ => none

inductive Statement where
  | importModule (path : List Name) (bound : Name) (bindLeaf : Bool)
  | importMembers (path : List Name) (bindings : List ImportName)
  | importStar (path : List Name)
  | assertMember (read : Reference) (expected : Atom)
  | assertIdentity (left right : Reference) (negated : Bool)
  | discardName (name : Name)

def checkedNames (names : List ImportName) : Bool :=
  !names.isEmpty && names.length ≤ 32 &&
    names.all (fun binding => exportName binding.member && flatName (binding.alias.getD binding.member))

inductive Translation (scope : Scope) : Stmt → Statement → Prop where
  | importModule {binding : ImportName}
      (requested : checkedPath (binding.member.splitOn ".") = true)
      (bound : flatName binding.moduleBinding = true) :
      Translation scope (.importModule binding)
        (.importModule (binding.member.splitOn ".") binding.moduleBinding binding.alias.isSome)
  | importMembers {path : List Name} {bindings : List ImportName}
      (moduleName : checkedPath path = true) (names : checkedNames bindings = true) :
      Translation scope (.importFrom path 0 bindings) (.importMembers path bindings)
  | importStar {path : List Name} (moduleName : checkedPath path = true) :
      Translation scope (.importStar path 0) (.importStar path)
  | assertMember {left right : Expr} {read : Reference} {expected : Atom}
      (reference : ReferenceTranslation scope left read) (field : read.fields.isEmpty = false)
      (literal : Dictionary.atom? right = some expected) :
      Translation scope (.assert_ (.comparison left [(.eq, right)]) none) (.assertMember read expected)
  | assertIs {left right : Expr} {lhs rhs : Reference}
      (first : ReferenceTranslation scope left lhs) (second : ReferenceTranslation scope right rhs) :
      Translation scope (.assert_ (.comparison left [(.is_, right)]) none) (.assertIdentity lhs rhs false)
  | assertIsNot {left right : Expr} {lhs rhs : Reference}
      (first : ReferenceTranslation scope left lhs) (second : ReferenceTranslation scope right rhs) :
      Translation scope (.assert_ (.comparison left [(.isNot, right)]) none) (.assertIdentity lhs rhs true)
  | discardName {name : Name} (reference : GlobalReference scope name) :
      Translation scope (.expression (.name name)) (.discardName name)

@[expose] def check (scope : Scope) (moduleNames : List Name) :
    (source : Stmt) → Option {statement // Translation scope source statement}
  | .importModule binding =>
    if requested : checkedPath (binding.member.splitOn ".") then
      if bound : flatName binding.moduleBinding then
        some ⟨_, .importModule requested bound⟩
      else none
    else none
  | .importFrom path 0 bindings =>
    if moduleName : checkedPath path then
      if names : checkedNames bindings then some ⟨_, .importMembers moduleName names⟩ else none
    else none
  | .importStar path 0 =>
    if moduleName : checkedPath path then some ⟨_, .importStar moduleName⟩ else none
  | .assert_ (.comparison left [(.eq, right)]) none => do
    let reference ← reference? scope moduleNames left
    if field : reference.val.fields.isEmpty = false then
      match literal : Dictionary.atom? right with
      | some expected => some ⟨.assertMember reference.val expected, .assertMember reference.property field literal⟩
      | none => none
    else none
  | .assert_ (.comparison left [(.is_, right)]) none => do
    let lhs ← reference? scope moduleNames left
    let rhs ← reference? scope moduleNames right
    return ⟨_, .assertIs lhs.property rhs.property⟩
  | .assert_ (.comparison left [(.isNot, right)]) none => do
    let lhs ← reference? scope moduleNames left
    let rhs ← reference? scope moduleNames right
    return ⟨_, .assertIsNot lhs.property rhs.property⟩
  | .expression (.name name) => do
    if moduleNames.isEmpty then none else
      return ⟨_, .discardName (← globalReference? scope name)⟩
  | _ => none

/-- Receiver candidates affect admission only. The native operand checks
the reached value after global lookup. -/
def Statement.moduleNames (before : List Name) : Statement → List Name
  | .importModule _ bound _ => bound :: before
  | .importMembers _ bindings =>
    before.filter (fun name => !(bindings.any fun binding => binding.alias.getD binding.member == name))
  | .importStar _ | .assertMember .. | .assertIdentity .. | .discardName _ => before

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules
