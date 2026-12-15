module

import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Thms
public meta import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Tests

private meta def agrees (p : Tree) (text : String) : Bool := Id.run do
  let .ok m := parseString text | return false
  let .ok o := Pipeline.toOutput {} m | return false
  let .ok bytes := Pipeline.compile {} text.toUTF8 | return false
  let .ok bare := Binary.moduleBytes o.payload | return false
  let .ok d := Binary.Decode.decodeModule bytes | return false
  return bytes == withNames p o && bare == stripped p &&
    d.output.metadata.names.labels == o.metadata.names.labels &&
    [bytes, bare].all fun b => (Wasm.Binary.Core.decode? b).any fun c =>
      Bridge.moduleEq c (core p) && (Wasm.Validation.validate? c).isSome && recover c == some p

private meta def mixed (i : Nat) : Tree :=
  .op .bind (.nest (.op .bind (.nest (.op .bind (.exit i)) (.op .k (.exit 1))))
    (.op .n (.op .bind (.nest (.exit 0) (.exit 0)))))

-- Three choices at the same site. After the children, the next binding uses slot 5.
#guard [0, 1, 2].all fun i => agrees (mixed i) (render (mixed i))
#guard slots Slots.start (mixed 2).layout == [2, 3, 4, 5]

-- A keyword used by the generated-name allocator, then a repeated source name.
private meta def shadow := "fn f(n:i32,k:i32){'loop: do {while n:(n-=k){" ++
  "'loop: do {while n:(n-=k){br_if 'loop k;}}br_if 'loop k;}}k=n;}"

#guard agrees (.nest (.exit 0) (.exit 0)) shadow
#guard !agrees (.nest (.exit 1) (.exit 0)) shadow
#guard (Pipeline.compile {} shadow.toUTF8).toOption !=
  (Pipeline.compile {} (render (.nest (.exit 0) (.exit 0))).toUTF8).toOption

-- Reject generated or absent labels, wrong back edges, and reuse of a child's slot.
#guard [0, 1, 3, 4, 6, 7, 8].all fun i => (recognize Slots.start 2 (terminal 0 i)).isNone
#guard (recognize Slots.start 2 ((terminal 0 5).take 6 ++ [.br 4])).isNone
#guard (recognize Slots.start 1 (enclose 0 (numeric Slots.start (.op .bind (.exit 1))) ::
  .localGet 0 :: .localSet 2 :: terminal 2 2)).isNone

-- The deepest source exit crosses the one-byte unsigned LEB boundary.
private meta def deep := (List.range 42).foldl (fun p _ => Tree.nest p (.exit 0)) (.exit 42)
#guard agrees deep (render deep)

-- The same two source positions have depths 4 and 9 across three different frames.
private meta def alternating (i : Nat) : Tree :=
  .op .bind (.bare (.nest (.bare (.op .bind (.exit i)) (.exit 1)) (.op .n (.exit 0)))
    (.op .bind (.nest (.exit 1) (.exit 0))))

#guard [0, 1].all fun i => agrees (alternating i) (render (alternating i))
#guard slots Slots.start (alternating 1).layout == [2, 3, 4]
#guard (List.range 12).filter (fun d =>
  (recognizeAt (.bare (.wrapped (.bare .base))) Slots.start 2 (terminal 0 d)).isSome) == [4, 9]

-- A bare loop between two source blocks of the same name. The inner block shadows
-- the outer one until its closing brace. The bare continuation again sees the outer one.
private meta def repeated := "fn f(n:i32,k:i32){'loop:do{while n:(n-=k){while n:(n-=k){" ++
  "'loop:do{while n:(n-=k){br_if 'loop k;}}br_if 'loop k;}br_if 'loop k;}}k=n;}"

#guard agrees (.bare (.nest (.exit 0) (.exit 0)) (.exit 0)) repeated
#guard !agrees (.bare (.nest (.exit 1) (.exit 0)) (.exit 0)) repeated

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Tests
