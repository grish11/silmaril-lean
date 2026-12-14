# Checking alternative SQLite p-code

[Length.check and CodecIR.check][defs] take the complete x86-64 byte
image, a list of typed raw Ghidra instructions and a list of packet rules. Here
is a [hand-written store packet][variants] in a candidate for the 784-byte image.

```lean
import Silmaril.Machine.X86.SqliteVarint.Certificate.Thms
open Silmaril.X86.SqliteVarint Certificate

#eval CodecIR.check codecImage (Variants.codec 17) (Variants.codecCert 17)
example : CodecIR.check codecImage (Variants.codec 17) (Variants.codecCert 17) = true :=
  (codec_variant 17).1
```

Each rule adds `8 * cells` bytes to every unique-space temporary in a packet.
Setting `orCopy` also replaces each `COPY d a` by `INT_OR d a a`. Return
packets stay unchanged under either rule. The checker compares the submitted
packet with the result of these edits, including PC, span and operation order.
The image must match byte for byte, including padding. Both lists must cover
all instruction markers. Wrong literals and extra packets fail. Rules need
not be unique when an edit has no effect.

## Contract

[The proof][proof] moves temporary lookups and writes through the remaining
operations. Each instruction starts with fresh scratch space. Registers,
flags and the caller survive the boundary. A second read of a scratch
operand adds no RAM access. The next PC and result agree at every step.

The [public theorems][thms] quantify over the submitted lists. Given
acceptance, `length_execution` and `codec_execution` equate raw interpreter
results at every PC and fuel. `length_sound`, `put_sound` and `get_sound`
establish successful native and candidate calls. Native fetch uses the
immutable image. The IR abstracts RET. Native checks the link read, return
target and stack advance separately from the ordered caller tape.

The [native contract][scope] covers every UInt64 length with a readable link
and short put/get on the backed layout. Put requires a value below 16,384.
Get requires one or two initialized digits ending below 128. The budgets
are 32 and 16, respectively. `threaded_iff`, `progress` and `order_iff`
cover scoped sequences and choices, including the same RAM between calls.
`converted` also covers the actual VEX and return-to-p-code programs when
the existing converters succeed. It does not check independent VEX inputs.

Acceptance is syntactic modulo two proved rules. Rejection is inconclusive.
Native agreement excludes long codec paths, hardware, arbitrary faults and
equality of full register files. No external lifter or certificate producer
is trusted.

## Replay

Use the repository's pinned Lean toolchain and Lake dependencies. From the
root, run the certificate build, transitive audit, fresh replay and tests.

```sh
tools/ghidra-varint/certificate/check.sh
```

The [driver][tests] runs the submitted terms, including deliberately wrong
programs with unchanged final bytes. It compares a densely edited lift with
native execution on 30 length inputs and 32,896 short calls. For the fixed
lifts, run the [native regression][baseline] separately. Its Git guard
requires commit `85ac37aaa59ccd5930995fd8292e90c2c942f30b`.

[defs]: ../../../Silmaril/Machine/X86/SqliteVarint/Certificate/Defs.lean
[variants]: ../../../Silmaril/Machine/X86/SqliteVarint/Certificate/Variants.lean
[proof]: ../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Certificate/Codec.lean
[thms]: ../../../Silmaril/Machine/X86/SqliteVarint/Certificate/Thms.lean
[scope]: ../../../Silmaril/Machine/X86/SqliteVarint/Short/Defs.lean
[tests]: Check.lean
[baseline]: ../native-x86/check.sh
