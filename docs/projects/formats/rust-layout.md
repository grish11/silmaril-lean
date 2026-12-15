# Checked Rust allocation layouts

[`RustLayout t`](../../../Silmaril/Prelude/RustLayout/Defs.lean), also spelled
`Rust.Layout t`, models the size and alignment of
[`std::alloc::Layout`](https://doc.rust-lang.org/std/alloc/struct.Layout.html).
The [scalar target](scalar-abis.md) determines pointer width, even when Lean
runs on a different machine. Arithmetic uses natural numbers. Checked
operations return `none` for an invalid input or an unrepresentable result.

`fromSizeAlign? t size align` accepts precisely a power-of-two alignment
that fits in `usize` and a size that rounds up to at most `isize::MAX`.
On i386 the latter limit is 2³¹ − 1, on both 64-bit targets 2⁶³ − 1.
Size zero permits even the highest alignment bit. Counts must fit in
`usize`, including for zero-sized elements.

| Operation | Result on success |
| --- | --- |
| `alignTo? a` | Validate `a`, take the larger alignment and keep the size. |
| `padToAlign` | Round the size up to `stride`. This operation is total. |
| `extend? next` | Return the unpadded layout and the next field's aligned offset. |
| `extendPacked? next` | Add sizes and retain only the first alignment. |
| `repeat? n` | Return the layout and stride. Insert gaps between copies only. |
| `repeatPacked? n` | Multiply the size and keep the alignment. |
| `array? n` | Require a size divisible by alignment, as for Rust sized types, then multiply. |

For size 6 and alignment 4, three repetitions occupy 22 bytes with
stride 8. Zero repetitions occupy 0 bytes and still report stride 8.
Packed operations can leave interior fields misaligned.

## Using ABI plans

`RustLayout.BoundedLike.toLayout t tag` uses the existing ABI size and alignment.
The trait certifies their validity for every tag of the type. Existing
clients of the former two-argument `Silmaril.LayoutLike t τ` should use
`RustLayout.BoundedLike t τ` and its namespace for conversions and laws.
The general [`Silmaril.LayoutLike α`](../object-layout.md) observes geometry.
For a checked allocation, both its projection and coercion return `toField`
without rounding the size.
Use `ofABI? t profile tag` or `ofField? t field` for arbitrary inputs.
`toField` preserves both counts. A layout itself works in `ABI.natural t`.

`ofPlan? t plan tailPad` checks the aggregate and leaves offsets, labels
and gaps in the original plan. For a declaration-order `#[repr(C)]`
record, request tail padding or call `padToAlign` after the last extension.
The [laws](../../../Silmaril/Prelude/RustLayout/Thms.lean) relate extension
to Placement and show that the LCM of layout alignments equals their maximum
(with 1 for an empty list). This models byte geometry only. It gives no
allocator, pointer validity, calling convention or default Rust field order.

`sequence? t layouts tailPad` takes a `List Silmaril.Layout` and checks
each field and the final allocation for power-of-two alignment and target
limits. It returns `some (allocation, rows)` on success, or `none` on
failure. The default keeps the unpadded size. `sequence?_eq_some` identifies
the rows with `OffsetSet.Placement.place layouts`, including zero-size markers.
`sequence?_isSome` characterizes exactly when the checks pass.

Save this example as `Demo.lean`.

```lean
module

import Silmaril.Prelude.RustLayout.Defs
meta import Silmaril.Prelude.RustLayout.Defs

open Silmaril Silmaril.ScalarABI

public def main : IO Unit := do
  let t := Target.x86_64SysV
  let first := RustLayout.BoundedLike.toLayout t Scalar.u8
  let second := RustLayout.BoundedLike.toLayout t Scalar.u128
  let some (record, offset) := first.extend? second | throw (IO.userError "overflow")
  IO.println s!"offset {offset}, padded size {record.padToAlign.size}, alignment {record.align}"
```

```sh
lake build --wfail Silmaril.Prelude.RustLayout.Axioms
lake env lean -DwarningAsError=true --run Demo.lean
lake env leanchecker --fresh Silmaril.Prelude.RustLayout.Examples
lake env leanchecker --fresh Silmaril.Prelude.ScalarABI.Examples
```

The example prints `offset 16, padded size 32, alignment 16`. The audit
builds the [kernel examples](../../../Silmaril/Prelude/RustLayout/Examples.lean)
and checks transitive axioms.

## Compiler comparison

The [optional test](../../../tests/formats/rust-layout/check.sh) generates
Rust constant assertions and C static assertions from Lean. It compares
scalar sizes and alignments, record offsets, checked results and overflow
cases without linking or running foreign binaries. Use Clang and Rust
1.95 or later for the stable repeat and packed methods. To reproduce
with [Rust 1.100.1](https://github.com/rust-lang/rust/blob/1.100.1/library/core/src/alloc/layout.rs)
and Clang 19, run from the repository root.

```sh
rustup toolchain install 1.100.1 --profile minimal
rustup target add --toolchain 1.100.1 i686-unknown-linux-gnu x86_64-unknown-linux-gnu x86_64-pc-windows-msvc
RUSTUP_TOOLCHAIN=1.100.1 tests/formats/rust-layout/check.sh
```
