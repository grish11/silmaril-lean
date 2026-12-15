module
import Silmaril.Prelude.CLayout.Examples
import Silmaril.Prelude.LayoutTree.Traversal.Defs
meta import Silmaril.Prelude.CLayout.Examples
meta import Silmaril.Prelude.LayoutTree.Traversal.Defs

open Silmaril.CLayout Silmaril.CLayout.Examples

public def main (args : List String) : IO Unit := do
  let abi : Silmaril.ScalarABI.Target ← match args with
    | ["64"] => pure .x86_64SysV
    | ["32"] => pure .i386SysV
    | ["win"] => pure .win64
    | _ => throw (IO.userError "expected 64, 32 or win")
  IO.println "typedef struct { char c; long x; } Inner;"
  IO.println "typedef union { char bytes[9]; double d; } Payload;"
  IO.println "typedef union __attribute__((packed)) { char bytes[9]; double d; } Dense;"
  IO.println "typedef struct { char tag; Payload u; Inner xs[2]; char tail; } Outer;"
  IO.println "typedef struct __attribute__((packed)) { char tag; Payload u; Inner xs[2]; char tail; } Packed;"
  let check (e : String) (n : Nat) := IO.println s!"_Static_assert({e} == {n}, \"{e}\");"
  for (name, (size, align, offsets), fields) in
      [("Inner", summary (inner.layout abi), ["c", "x"]),
       ("Payload", summary (payload.layout abi), ["bytes", "d"]),
       ("Dense", summary ({payload with packed := true}.layout abi), ["bytes", "d"]),
       ("Outer", summary ((envelope false).layout abi), ["tag", "u", "xs", "tail"]),
       ("Packed", summary ((envelope true).layout abi), ["tag", "u", "xs", "tail"])] do
    check s!"sizeof({name})" size
    check s!"_Alignof({name})" align
    for (field, off) in fields.zip offsets do
      check s!"__builtin_offsetof({name}, {field})" off
  let tree := Silmaril.LayoutTree.resolve abi (envelope true).ty
  let some x := tree.leafAt? [2, 1, 1] | throw (IO.userError "missing xs[1].x")
  unless x.offset == ((envelope true).layout abi).offset 2 + (inner.layout abi).size +
      (inner.layout abi).offset 1 do
    throw (IO.userError "nested offset disagrees with direct member placements")
  check "__builtin_offsetof(Packed, xs[1].x)" x.offset
