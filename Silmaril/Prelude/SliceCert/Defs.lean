module

public meta import Lean.Elab.Term
meta import Lean.OriginalConstKind

/-! An index of closed equations for selected pieces of a declaration. A producer supplies
the operation and its typed arguments. Consumers retrieve the original theorem as a term. -/

public meta section

namespace Silmaril.SliceCert

open Lean

/-- A selector is the array of closed, canonical arguments after the root argument of
`op`. Argument types and constructors distinguish selectors, including paths and byte ranges.
Use fully qualified constants and monomorphic operations and roots. -/
structure Key where
  root : Name
  op : Name
  selector : Array Expr
  deriving BEq, Hashable

def Key.lhs (key : Key) : Expr :=
  mkAppN (mkApp (mkConst key.op) (mkConst key.root)) key.selector

private structure Entry where
  key : Key
  theoremName : Name

private def insert (index : Std.HashMap Key (Array Name)) (entry : Entry) :
    Std.HashMap Key (Array Name) :=
  index.alter entry.key fun names => some ((names.getD #[]).push entry.theoremName)

private initialize certificates : SimplePersistentEnvExtension Entry (Std.HashMap Key (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := insert
    addImportedFn := fun modules => modules.foldl (fun index entries => entries.foldl insert index) {}
  }

private def checkTheorem (key : Key) (theoremName : Name) : CoreM Unit := do
  let env ← getEnv
  let some theoremInfo := env.find? theoremName
    | throwError "slice certificate `{theoremName}` must be a public theorem"
  unless !isPrivateName theoremName && wasOriginallyTheorem env theoremName do
    throwError "slice certificate `{theoremName}` must be a public theorem"
  unless theoremInfo.levelParams.isEmpty &&
      theoremInfo.type.eq?.any (fun (_, lhs, _) => lhs == key.lhs) do
    throwError "slice certificate `{theoremName}` must be an equation with left side {key.lhs}"

/-- Register a public theorem whose left side is exactly the keyed application. Producers
can call this after emitting their declarations. A key has at most one registration. -/
def register (key : Key) (theoremName : Name) : CoreM Unit := withExporting do
  checkTheorem key theoremName
  if let some previous := (certificates.getState (← getEnv)).get? key then
    throwError "duplicate slice certificate for {key.lhs}: {previous.toList}"
  modifyEnv fun env => certificates.addEntry env ⟨key, theoremName⟩

/-- Resolve the key to a kernel-checked equality proof. Conflicting imports also fail lookup. -/
def proof (key : Key) : CoreM Expr := do
  let some names := (certificates.getState (← getEnv)).get? key
    | throwError "no slice certificate registered for {key.lhs}"
  let #[name] := names
    | throwError "conflicting slice certificates for {key.lhs}: {names.toList}"
  checkTheorem key name
  return mkConst name

end Silmaril.SliceCert
