# Scalar ABI layouts

Ask `ABI.layout profile tag` for a pair of byte counts, size first and
alignment second. The [scalar tables](../../../Silmaril/Prelude/ScalarABI/Defs.lean)
describe storage. The [instances and laws](../../../Silmaril/Prelude/ScalarABI/Thms.lean)
supply `ABI.Aligned`, including its inherited `ABI.HasSize`.

## Native targets

Within `Silmaril.ScalarABI`, one `Target` selects the C, fixed-width or
Rust table according to the type of the tag. These are specific x86 targets
with ordinary field alignment. ILP32, LP64 and LLP64 alone do not determine
alignment.

| Target | C data model | `long` | `void *` | `long long`, `double`, `i64`, `u64`, `f64` |
| --- | --- | --- | --- | --- |
| `i386SysV` | ILP32 | (4, 4) | (4, 4) | (8, 4) |
| `x86_64SysV` | LP64 | (8, 8) | (8, 8) | (8, 8) |
| `win64` | Microsoft x64 LLP64 | (4, 4) | (8, 8) | (8, 8) |

- `CScalar` keeps plain, signed and unsigned char distinct. C `char` occupies
  one byte, short two, and int and float four, each aligned to its size.
  For Lean `Char` and UTF-8 compatibility, see [object layouts](../object-layout.md#character-compatibility).
  Unsigned ranks follow the corresponding signed ranks. `.pointer` models
  `void *`. There are no tags for long double, enums, bit-fields or vectors.
- `CInt128.signed` and `.unsigned` model GNU C's
  [128-bit extension](https://gcc.gnu.org/onlinedocs/gcc/_005f_005fint128.html)
  on `x86_64SysV` only, both (16, 16). The separate tags have no
  `ABI.Aligned` instance for i386 or Microsoft C. Other Windows compilers
  may offer extensions outside the Microsoft C profile.
- `Scalar` has signed and unsigned 8-, 16-, 32-, 64- and 128-bit integers and
  32- and 64-bit floats. `RustScalar.number` embeds those tags. Rust
  `.bool` uses (1, 1), `.char` uses (4, 4), and `.usize` and `.isize`
  use the pointer column. The Rust examples assume `#[repr(C)]` on a
  struct of these scalars. Default `repr(Rust)` does not guarantee
  declaration order. References, fat pointers and dynamically sized types
  are outside these tables.

The C sources are the **Scalar Types** tables of the
[i386 System V ABI](https://gitlab.com/x86-psABIs/i386-ABI/-/blob/20ec676cd56d41f6141037edfbeeb2b0681c6fb4/low-level-sys-info.tex)
and [AMD64 System V ABI](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/e1ce098331da5dbd66e1ffc74162380bcc213236/x86-64-ABI/low-level-sys-info.tex),
and Microsoft's [x64 storage layout](https://learn.microsoft.com/en-us/cpp/build/x64-software-conventions?view=msvc-170#x64-type-and-storage-layout)
and [integer types](https://learn.microsoft.com/en-us/cpp/cpp/data-type-ranges?view=msvc-170).
The AMD64 model uses LP64 and excludes x32. Compiler options that change
field alignment are outside the natural profiles.

See the Rust Reference for [primitive layout](https://doc.rust-lang.org/reference/type-layout.html#primitive-data-layout)
and [struct placement](https://doc.rust-lang.org/reference/type-layout.html#reprc-structs).
The Rust 1.90.0 target examples are
[`i686-unknown-linux-gnu`](https://github.com/rust-lang/rust/blob/1.90.0/compiler/rustc_target/src/spec/targets/i686_unknown_linux_gnu.rs),
[`x86_64-unknown-linux-gnu`](https://github.com/rust-lang/rust/blob/1.90.0/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnu.rs)
and [`x86_64-pc-windows-msvc`](https://github.com/rust-lang/rust/blob/1.90.0/compiler/rustc_target/src/spec/targets/x86_64_pc_windows_msvc.rs),
in table order. Both Rust 128-bit integers use (16, 16) on all three
targets, including i686. See the [Rust alignment change](https://blog.rust-lang.org/2024/03/30/i128-layout-update/)
and [checked allocation layouts](rust-layout.md) for compiler comparisons
and bounded conversion of these tags.

## WIT and WebAssembly

`WitABI.canonical` gives `WitScalar` the canonical ABI's in-memory
[alignment](https://github.com/WebAssembly/component-model/blob/fcdecfa312c904f46546ab9bc68a686a5c4157f9/design/mvp/CanonicalABI.md#alignment)
and [element size](https://github.com/WebAssembly/component-model/blob/fcdecfa312c904f46546ab9bc68a686a5c4157f9/design/mvp/CanonicalABI.md#element-size).
Both counts are 1 for bool, 4 for char, and the bit width divided by 8 for
each signed integer, unsigned integer or float. Strings, lists, resources
and the flattening of component function parameters are outside this profile.

`WasmABI.linearMemory` models naturally aligned, full-width numeric memory
slots. `WasmNumeric.i32` and `.f32` use (4, 4), `.i64` and `.f64` use
(8, 8). This choice does not prescribe a record ABI or a physical layout for
the core operand stack. The binary memory argument stores an exponent.
`alignLog2` gives 2 or 3 for natural alignment. [Validation](https://webassembly.github.io/spec/core/valid/instructions.html#valid-memarg)
allows smaller exponents for ordinary accesses, and
[execution](https://webassembly.github.io/spec/core/exec/instructions.html#exec-memarg)
allows unaligned effective addresses. Narrow accesses, atomics, SIMD and
reference types are outside the profile.

## Comparing and placing fields

`ABI.SameLayout` compares size and alignment only. A successful comparison
does not establish bit representation, valid values, safe aliasing or
calling-convention compatibility. Equal parameters leave distinct tags in
the plan's rows. `c_layout64_iff` characterizes all modeled C tags that
agree between the two 64-bit targets. `numeric_layout_i386_iff` identifies
the alignment exception for 8-byte numeric tags.

For a list of numeric tags, `ABI.dense_map` transports the dense layout
from i386 to AMD64 using the size-preserving identity map. On the two
64-bit targets the identity also preserves alignment. `ABI.natural_map`
applies there and to the translation `RustScalar.number` on any selected
target. These laws compare field geometry even when the tag types differ.

Save the following as `ScalarDemo.lean` and run the commands below.

```lean
module

import Silmaril.Prelude.ScalarABI.Thms
import Silmaril.Prelude.ABI.Placement.Defs
meta import Silmaril.Prelude.ScalarABI.Thms
meta import Silmaril.Prelude.ABI.Placement.Defs

open Silmaril Silmaril.ScalarABI Target

example : ABI.SameLayout x86_64SysV CScalar.pointer win64 CScalar.pointer := rfl
example : ¬ ABI.SameLayout x86_64SysV CScalar.long win64 CScalar.long := by decide
example : ABI.SameSize i386SysV Scalar.i64 x86_64SysV Scalar.i64 := rfl
example : ¬ ABI.SameLayout i386SysV Scalar.i64 x86_64SysV Scalar.i64 := by decide

public def main : IO Unit := do
  let tags : List CScalar := [.char, .long, .char]
  for p in [ABI.natural x86_64SysV tags, ABI.natural win64 tags, ABI.dense x86_64SysV tags] do
    IO.println s!"{p.spans.map Span.start}  {p.extent}  {p.endOffset true}"
```

```sh
lake build --wfail Silmaril.Prelude.ScalarABI.Examples
lake env lean -DwarningAsError=true --run ScalarDemo.lean
```

Each line gives the field offsets, the end of the last field and the end
after tail padding.

```text
[0, 8, 16]  17  24
[0, 4, 8]  9  12
[0, 1, 9]  10  10
```

Natural placement uses each field's alignment. For these power-of-two
alignments the common alignment is the maximum. Dense placement uses
alignment 1 and recomputes offsets. It neither inserts padding fields at the
old offsets nor certifies that any compiler packing option matches the plan.
The [kernel-checked examples](../../../Silmaril/Prelude/ScalarABI/Examples.lean)
also exercise interior and tail padding, Rust records and WIT/Wasm comparisons.
