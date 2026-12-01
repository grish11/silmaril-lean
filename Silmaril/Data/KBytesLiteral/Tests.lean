module

import Silmaril.Data.KBytesLiteral.Producer
public import Silmaril.Prelude.Bytes.Literal.Elab
import Silmaril.Prelude.Bytes.Literal.Thms
meta import Lean.Elab.GuardMsgs

namespace Silmaril.Data.KBytesLiteral.Examples

open KBytes

example : sample.block? 3 = some sample_3 := by
  fail_if_success rfl
  exact byte_cert% sample block 3

example : (sample.block? 4).map KBytes.len = some 2 := by
  rw [byte_cert% sample block 4]
  rfl

example : sample.window? 4 8 = some (.leaf 4 0x08070605) :=
  byte_cert% sample window 4 to 8

example : (sample.window? 7 11).bind (fun bytes => bytes.readLE 1 2) = some 0x0a09 := by
  fail_if_success rw [byte_cert% sample window 4 to 8]
  rw [byte_cert% sample window 7 to 11]
  rfl

example : (sample.window? 18 18).map KBytes.len = some 0 := by
  rw [byte_cert% sample window 18 to 18]
  rfl

example : sample_7_to_11.wf = true :=
  (Literal.window?_spec (byte_cert% sample window 7 to 11)).2.2.1

-- Invalid queries on a checked source and rejection of malformed input.
private def small : Literal := ⟨.leaf 2 0x0201, 1, by decide, rfl⟩

example : small.window? 2 1 = none := rfl
example : small.window? 1 3 = none := rfl
example : small.window? 3 3 = none := rfl
example : small.block? 2 = none := rfl
example : (Literal.ofKBytes? (.node 5 (.leaf 1 1) (.leaf 1 2)) 1).isNone = true := rfl
example : (Literal.ofKBytes? (.leaf 1 1) 0).isNone = true := rfl

/-- error: no slice certificate registered for sample.window? 1 3 -/
#guard_msgs in
example : sample.window? 1 3 = some sample_4_to_8 := byte_cert% sample window 1 to 3

namespace Other

kbytes_literal sample block_size 2 size 3 chunks [0x2211, 0x33] blocks [1] windows []

example : sample.block? 1 = some (.leaf 1 0x33) := byte_cert% sample block 1

kbytes_literal wide block_size 64 size 65 chunks [0xab283741, 0x3e] blocks [0] windows []

example : (wide.block? 0).map KBytes.len = some 64 := by
  rw [byte_cert% wide block 0]
  rfl

/-- error: slice certificate `Silmaril.Data.KBytesLiteral.Examples.Other.sample_1_eq` must be an equation with left side sample.block? 0 -/
#guard_msgs (whitespace := lax) in
run_cmd do
  Lean.Elab.Command.liftCoreM <| SliceCert.register
    ⟨``sample, ``Literal.block?, #[Lean.mkNatLit 0]⟩ ``sample_1_eq

/-- error: duplicate slice certificate for sample.block? 1: [Silmaril.Data.KBytesLiteral.Examples.Other.sample_1_eq] -/
#guard_msgs in
run_cmd do
  Lean.Elab.Command.liftCoreM <| SliceCert.register
    ⟨``sample, ``Literal.block?, #[Lean.mkNatLit 1]⟩ ``sample_1_eq

/-- error: kbytes_literal: selection `Silmaril.Data.KBytesLiteral.Examples.Other.bad_1_to_3` is outside the logical bounds -/
#guard_msgs in
kbytes_literal bad block_size 2 size 2 chunks [0x2211] blocks [] windows [(1, 3)]

/-- error: kbytes_literal: declaration name collision `Silmaril.Data.KBytesLiteral.Examples.Other.duplicate_0` -/
#guard_msgs in
kbytes_literal duplicate block_size 2 size 2 chunks [0x2211] blocks [0, 0] windows []

private def occupied_0 : Nat := 0

/-- error: kbytes_literal: declaration name collision `Silmaril.Data.KBytesLiteral.Examples.Other.occupied_0` -/
#guard_msgs in
kbytes_literal occupied block_size 2 size 2 chunks [0x2211] blocks [0] windows []

/-- error: kbytes_literal: chunk 1 exceeds its 1 logical bytes -/
#guard_msgs in
kbytes_literal padded block_size 2 size 3 chunks [0x2211, 0x4433] blocks [] windows []

end Other
end Silmaril.Data.KBytesLiteral.Examples
