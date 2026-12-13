module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.StructMember.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Resolve.StructMember.Slots

/-! Struct member resolution in an existing environment. Type slots count all
member kinds. Lookup never compares type bodies, and field names need only be
unique within the selected owner. Kind, bounds, packing and mutability checks
belong to validation. -/

public section

namespace Silmaril.Wasm.Wax.Full.Resolve.StructMember

/-- The diagnostic label does not affect which slot resolves. -/
theorem resolve_iff (sp : Space) (what : String) (t : Target.TIdx) (i : Nat) :
    sp.resolve what t = .ok i ↔ Slot sp t i :=
  Proofs.Wasm.Wax.Full.Resolve.StructMember.resolve_iff sp what t i

/-- Other owners may bind the same field name at different positions. -/
theorem field_iff (env : Env) (i : Nat) (f : Target.TIdx) (j : Nat) :
    field env i f = .ok j ↔ FieldSlot env i f j :=
  Proofs.Wasm.Wax.Full.Resolve.StructMember.field_iff env i f j

/-- Ordinary, signed and unsigned reads use the same pair of slots. -/
theorem get_iff (env : Env) (ls : Labels) (s : Option Target.Signage)
    (t f : Target.TIdx) (i j : Nat) :
    plain env ls (.structGet s t f) = .ok (.structGet s i j) ↔
      Slot env.types t i ∧ FieldSlot env i f j :=
  Proofs.Wasm.Wax.Full.Resolve.StructMember.get_iff env ls s t f i j

/-- A write resolves the owner before looking up the field. Each immediate
may independently be symbolic or numeric. -/
theorem set_iff (env : Env) (ls : Labels) (t f : Target.TIdx) (i j : Nat) :
    plain env ls (.structSet t f) = .ok (.structSet i j) ↔
      Slot env.types t i ∧ FieldSlot env i f j :=
  Proofs.Wasm.Wax.Full.Resolve.StructMember.set_iff env ls t f i j

end Silmaril.Wasm.Wax.Full.Resolve.StructMember
