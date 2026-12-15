module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Source
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Core
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Text
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Validation.Check.Validate

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops

/-- Both production parser routes agree on a located member of the source grammar. -/
structure Parsed (text : String) (p : Plan) (m : Module Loc) : Prop where
  admitted : Admitted p m
  string : parseString text = .ok m
  bytes : parseBytes text.toUTF8 = .ok m

/-- Generated names are existential. The target payload is independent of them. -/
def Lowered (p : Plan) (m : Module Loc) : Prop :=
  ∃ x ts, x ≠ "e" ∧ TextArm Slots.start x p ts ∧
    Lower.lowerModule m = .ok (textModule p x ts) ∧
    Resolve.module_ {} (textModule p x ts) = .ok (output p x ts) ∧
    Pipeline.toOutput {} m = .ok (output p x ts)

structure Compiled (p : Plan) (m : Module Loc) : Prop where
  lowered : Lowered p m
  project : Bridge.toCoreModule (target p) = .ok (moduleCore p, {})
  compileCore : RoundTrip.compileCore m = .ok (moduleCore p)
  checked : (Wasm.Validation.validate? (moduleCore p)).isSome
  valid : Wasm.Validation.ModuleValid (moduleCore p)
  recover : inverse? (moduleCore p) = some p

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops
