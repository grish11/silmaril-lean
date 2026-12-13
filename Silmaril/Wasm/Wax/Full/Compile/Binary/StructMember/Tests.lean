module

import Silmaril.Wasm.Wax.Full.Compile.Binary.StructMember.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

namespace Silmaril.Wasm.Wax.Full.Binary.StructMember

example (i k j : Nat) (hi : i < 2 ^ 32) (hk : k < 2 ^ 32) (hj : j < 2 ^ 32) (h : i ≠ k) :
    octets 0x05 i j ≠ octets 0x05 k j := by
  intro eq
  have same := (set i j hi hj).injective (set k j hk hj) eq
  exact h (by simpa using same)

meta section

#guard (instrBytes (.structGet none 127 128)).toOption == some [0xfb, 2, 127, 128, 1]
#guard (instrBytes (.structGet (some .signed) 128 127)).toOption == some [0xfb, 3, 128, 1, 127]
#guard (instrBytes (.structGet (some .unsigned) 0 0xffffffff)).toOption ==
  some [0xfb, 4, 0, 255, 255, 255, 255, 15]
#guard (instrBytes (.structSet 0xffffffff 0)).toOption == some [0xfb, 5, 255, 255, 255, 255, 15, 0]
#guard (instrBytes (.structGet none (2 ^ 32) 0)).toOption.isNone
#guard (instrBytes (.structSet 0 (2 ^ 32))).toOption.isNone

-- Consume one instruction starting after a prefix, stopping before the next opcode.
#guard match (do Decode.instr (← Decode.fuel) : Decode.Dec Target.BInstr).run
    { bytes := ⟨#[0, 0xfb, 4, 128, 1, 127, 0x01]⟩, pos := 1 } with
  | .ok (.structGet (some .unsigned) 128 127, c) => c.pos == 6
  | _ => false

-- The padded owner index decodes as 1 and is written back in one byte.
#guard match Decode.exprOf ⟨#[0xfb, 5, 0x81, 0, 0, 0x0b]⟩ with
  | .ok [a] => (instrBytes a).toOption == some [0xfb, 5, 1, 0]
  | _ => false

-- Change only the write owner between identical struct declarations.
private def moduleWithOwner (i : Nat) : Target.Output :=
  let group (t : Target.BCompType) : Target.BRecType :=
    #[(none, { typ := t, supertype := none, final := true })]
  let st := group (.struct #[(none, ⟨true, .packed .i8⟩)])
  { payload := {
      types := [st, st, group (.func ⟨#[], #[]⟩)]
      functions := [2]
      code := [⟨[], [.structNewDefault 0, .const (.i32 7), .structSet i 0]⟩] } }

private def decodedOwner (i : Nat) : Option Nat := do
  let bs ← (outputBytes (moduleWithOwner i)).toOption
  let d ← (Decode.decodeModule bs).toOption
  match d.output.payload.code with
  | [⟨[], [.structNewDefault 0, .const (.i32 7), .structSet k 0]⟩] => some k
  | _ => none

#guard decodedOwner 0 == some 0 && decodedOwner 1 == some 1

end

end Silmaril.Wasm.Wax.Full.Binary.StructMember
