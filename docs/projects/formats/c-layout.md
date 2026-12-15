# C structs and unions

[Records](../../../Silmaril/Prelude/CLayout/Defs.lean) use declaration indices
`Fin n` and a fixed vocabulary of leaf IDs. A profile implements `ABI.Aligned`
for that vocabulary. Start with the [C scalar profiles](scalar-abis.md).

```lean
module
import Silmaril.Prelude.CLayout.Thms
open Silmaril Silmaril.CLayout

structure Entry where
  tag : UInt8
  count : Ranked .long Int64

def Entry.record : Record ScalarABI.CScalar 2 where
  members i := if i = 0 then HasType.ty UInt8 else HasType.ty (Ranked .long Int64)

instance : HasType Entry := ⟨Entry.record.ty⟩
def Entry.layout (abi : ScalarABI.Target := .x86_64SysV) := Entry.record.layout abi

example : (Entry.layout).offset 1 = 8 := by decide +kernel
example : (Entry.layout .win64).size = 8 := by decide +kernel
example : (storage Entry).size = 16 := by decide +kernel
example : {Entry.record with packed := true}.defaultLayout.size = 9 := by decide +kernel
```

`r.defaultLayout` selects Linux x86-64 System V. Use `r.ty` for a nested
member or `.array r.ty count` for a member array. `Family ι k` assigns a
record to each `Fin k` ID, possibly with different field counts. Its
`layouts abi` gives the indexed results. Its `profile abi` lets another
family use these IDs as leaves. By-value nesting is finite. Pointers are leaves.

## Reading the result

All quantities are in bytes. A struct advances to the next aligned start
and rounds the final extent up to the aggregate alignment. A union starts
**every arm at zero** and rounds the largest width up. `packed := true`
sets immediate member alignments to one. Nested objects keep their internal
and tail padding. An array uses the complete element size as its stride.

`l.field` gives whole-object storage. `l.member i` gives effective member
storage and `l.row i` includes its index and span. The
[theorems](../../../Silmaril/Prelude/CLayout/Thms.lean) prove bounds,
alignment and struct ordering. Alignment is the least common multiple,
equal to the maximum for power-of-two alignments. `Record.c_alignment_max`
proves the maximum rule for nested C objects. Custom array elements
need a size divisible by alignment. `c_strided` proves this for the C profiles.

| Consumer | Contract |
| --- | --- |
| Typed wrappers | `HasType.ty α` describes a Lean type. `Ranked .long Int64` selects C long even on LLP64. A codec needs separate width and representation evidence. |
| Byte plans | `r.plan_fields abi` selects dense or natural placement. For a struct, equality of effective fields gives `plan_size`, `plan_alignment` and `plan_spans` for a tail-padded plan with arbitrary labels. `plan_width` also covers packed byte schemas with tail padding disabled. |
| [Compiler targets](target-triples.md) | Pass the resolved `Target.ScalarProfile` to `r.layout`. `target_layout` describes the standard fallback. Specific leaf instances can override it. |
| [Rust allocation](rust-layout.md) | `RustLayout.ofField? t l.field` checks alignment and target limits for either kind. `rust_plan` proves agreement with checked struct plans, including failure. |
| [System V](../../../Silmaril/X86/SystemV/Layout/Thms.lean) | `aggregateLayout` selects LP64. `AggregateLayout.ofStruct_wellFormed` recovers the named certificate for positive-width structs. |
| [Native compiler](../../../Silmaril/Machine/SystemV/Abi/Ctypes/Thms.lean) | Resolved fields use the same geometry for member lookup and classification. Declared alignment and flexible members are handled by the adapter. Register classes remain a separate calculation. |

Import [CLayout.Interop.Thms](../../../Silmaril/Prelude/CLayout/Interop/Thms.lean)
for target and allocator agreement. The generic model permits empty records
(size zero, alignment one) and zero-length arrays. It does not check ISO C
declaration validity, machine-size overflow, bit-fields, active union arms,
or ABI-specific calling conventions. The native frontend still rejects
unresolved attributes, including packing metadata.

## Run the examples

```sh
lake build --wfail +Silmaril.Prelude.CLayout.Axioms \
  +Silmaril.Compiler.Native.Layout.Examples +Silmaril.X86.SystemV.Layout.Examples \
  +Silmaril.Machine.SystemV.Abi.Ctypes.Thms +Silmaril.X86.ABI.SysV.Contract.Thms
tests/formats/c-layout/check.sh
for m in Silmaril.Prelude.CLayout.{Defs,Thms,Examples,Interop.Thms,Interop.Examples} \
  Silmaril.Proofs.Prelude.CLayout.Geometry Silmaril.Proofs.X86.SystemV.Layout.Struct \
  Silmaril.X86.SystemV.Layout.{Defs,Thms,Examples} Silmaril.Machine.SystemV.Abi.Ctypes.{Defs,Thms} \
  Silmaril.Compiler.Native.Layout.Examples Silmaril.Proofs.X86.ABI.SysV.Contract.Bridge; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit 1
done
```

The [compiler probe](../../../tests/formats/c-layout/Compare.lean) generates
C11 assertions from [Lean fixtures](../../../Silmaril/Prelude/CLayout/Examples.lean).
It uses GCC and the pinned Clang on Linux x86-64 and i386, plus Clang's
Windows x64 GNU target. These are finite comparisons. The packing convention
follows [GCC's type attribute](https://gcc.gnu.org/onlinedocs/gcc/Common-Type-Attributes.html).
Kernel replay checks each named module over its compiled imports.
