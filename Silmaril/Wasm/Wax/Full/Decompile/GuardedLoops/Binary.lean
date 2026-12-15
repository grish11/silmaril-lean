module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Bytes
public import Silmaril.Wasm.Binary.Core.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

/-- The output whose encoding is requested by production moduleBytes. -/
def plainOutput (p : Plan) : Target.Output := { payload := target p }

/-- The labelled text is not required to use particular generated strings. -/
def Produced (p : Plan) (o : Target.Output) : Prop :=
  ∃ x ts, x ≠ "e" ∧ TextArm Slots.start x p ts ∧ o = output p x ts

structure Readback (p : Plan) (o : Target.Output) (b : ByteArray) : Prop where
  core : Wasm.Binary.Core.decode? b = some (moduleCore p)
  wax : ∃ d, Binary.Decode.decodeModule b = .ok d ∧ d.output = o ∧
    d.extras = [] ∧ d.outside = [] ∧ d.normalized = []
  recover : (Wasm.Binary.Core.decode? b).bind inverse? = some p

/-- Encoding and validation do not require the binary readers' allocation limit. -/
structure Written (p : Plan) (o : Target.Output) (b : ByteArray) : Prop where
  payload : o.payload = target p
  write : Binary.outputBytes o = .ok b
  encodes : Wasm.Binary.Core.Encodes b.data.toList (moduleCore p)
  project : Bridge.toCoreModule o.payload = .ok (moduleCore p, {})
  checked : (Wasm.Validation.validate? (moduleCore p)).isSome
  valid : Wasm.Validation.ModuleValid (moduleCore p)
  readback : count p ≤ 50000 → Readback p o b

structure Result (text : String) (p : Plan) (m : Module Loc) (o : Target.Output) : Prop where
  parsed : Parsed text p m
  compiled : Compiled p m
  shape : Produced p o
  output : Pipeline.toOutput {} m = .ok o
  plain : Binary.moduleBytes o.payload = .ok (bare p)
  stripped : Written p (plainOutput p) (bare p)
  defaultWrite : NamesFit o →
    Pipeline.compile {} text.toUTF8 = .ok (named p o) ∧ Written p o (named p o)

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
