module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Resolve.StructMember

/-- Numeric indices pass through. A symbolic name must occur at exactly one index,
counting anonymous entries as slots. -/
def Slot (sp : Space) : Target.TIdx → Nat → Prop
  | .num n, i => n = i
  | .id name, i => ∀ k : Nat, sp[k]? = some (some name) ↔ k = i

/-- A named field uses the first field space registered for the absolute owner index.
A numeric field needs no registration. -/
def FieldSlot (env : Env) (owner : Nat) : Target.TIdx → Nat → Prop
  | .num n, j => n = j
  | .id name, j => ∃ sp, env.fields.find? (·.1 == owner) = some (owner, sp) ∧ Slot sp (.id name) j

end Silmaril.Wasm.Wax.Full.Resolve.StructMember
