# Resident Forth engine

This interface describes a program and two stacks in one private Wasm
memory32. The [packed interpreter](../ForthVM/README.md) has a different ABI.
See the [Forth project](../../../../docs/projects/forth/README.md) for the
abstract language and other implementations.

## Memory layout

The program and stacks share sixteen-byte records with four i32 lanes.
Record zero is the header. Indices start at zero.

| Byte offset within record | Header | Record `i + 1` |
| --- | --- | --- |
| 0 | instruction address | opcode at `i` |
| 4 | data depth | immediate at `i` |
| 8 | return depth | data cell `i` |
| 12 | program length | return address `i` |

Stacks grow from index zero toward higher indices. The top is at depth
minus one. All lanes grow together, so a stack can expand without moving
the program or the other stack. This costs sixteen bytes per record even
when only one lane is in use. One page holds 4,095 payload records.
`Bounds.valid` permits any independent counts from zero to 2²⁸ − 1.
`Bounds.growing` uses the three address-space maxima. Actual allocation
can fail sooner.

[Defs](Defs.lean) fixes the raw instruction pair, opcode numbers and signed
status codes. [Thms](Thms.lean) proves that distinct locations occupy
disjoint aligned intervals, that checked addresses fit in i32, and that
opcodes round-trip and status codes are distinct. These layout and encoding
theorems alone make no claim about allocation, Wasm execution or linking.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Thms'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Thms
```
