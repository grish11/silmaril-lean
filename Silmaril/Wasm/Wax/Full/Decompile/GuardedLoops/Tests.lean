module

import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Thms
public meta import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Tests

open Wire

private meta def agrees (p : Plan) : Bool := Id.run do
  let t := spelling p
  let .ok m := parseBytes t.toUTF8 | return false
  let .ok o := Pipeline.toOutput {} m | return false
  let .ok n := Pipeline.compile {} t.toUTF8 | return false
  let .ok b := Binary.moduleBytes o.payload | return false
  let .ok nd := Binary.Decode.decodeModule n | return false
  let .ok bd := Binary.Decode.decodeModule b | return false
  return b == bare p && n == named p o && b != n &&
    nd.output.metadata.names.labels == o.metadata.names.labels && bd.output.metadata.names.labels.isEmpty &&
    [b, n].all fun a => (Wasm.Binary.Core.decode? a).any fun c =>
      Bridge.moduleEq c (moduleCore p) && (Wasm.Validation.validate? c).isSome && inverse? c == some p

-- The next binding after the child cannot reuse the child's slot.
#guard agrees (.op .bind (.child (.op .bind .exit) (.op .k (.op .bind (.child .exit .exit)))))
#guard agrees (.child (.op .n .exit) .exit)
-- Multi-byte indices for locals, source exits, and preorder label names.
#guard agrees (.child ((List.range 127).foldl (fun q _ => .op .bind q) .exit) (.op .bind .exit))
#guard agrees ((List.range 64).foldl (fun q _ => .child q .exit) .exit)

-- A child must use its own source depth and back edge and leave its slot reserved.
#guard (readArm Slots.start 2 (wrap 0 (terminal 0 2) :: terminal 0 2)).isNone
#guard (readArm Slots.start 2 (wrap 0 ((terminal 0 4).take 6 ++ [.br 3]) :: terminal 0 2)).isNone
#guard (readArm Slots.start 2 (wrap 0 (arm Slots.start 4 (.op .bind .exit)) ::
  .localGet 0 :: .localSet 2 :: terminal 2 2)).isNone

-- Outside the admitted grammar an unstepped spelling can produce the same binary.
#guard (Pipeline.compile {} "fn f(n:i32,k:i32){'e: do {while n {let n:i32=n;br_if 'e k;n-=k;}}k=n;}".toUTF8).toOption.any fun b =>
  (Pipeline.compile {} (spelling (.op .bind .exit)).toUTF8).toOption == some b

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Tests
