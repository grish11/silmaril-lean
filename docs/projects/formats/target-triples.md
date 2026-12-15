# x86 Linux target triples

Import [Target.Thms](../../../Silmaril/Prelude/Target/Thms.lean) for recognition
and scalar layout. In `Silmaril.Target`, `Triple` is `String × String × String`.
Its fields are architecture, vendor and system. The system includes the
environment, so `linux-gnu` and `linux-musl` occupy different values of the
third field. An empty vendor records omission.

| Family | 64-bit GNU example | 32-bit GNU example |
| --- | --- | --- |
| Clang | `clang64` · `x86_64-unknown-linux-gnu` | `clang32` · `i386-unknown-linux-gnu` |
| GCC | `gcc64` · `x86_64-linux-gnu` | `gcc32` · `i686-linux-gnu` |
| Rust | `rust64` · `x86_64-unknown-linux-gnu` | `rust32` · `i686-unknown-linux-gnu` |

## Recognition and identity

`parse? f text` and `fromTriple? f raw` return an `Option (X86Linux f)`.
For Clang and GCC the vocabulary combines `i386`, `i686` or `x86_64` with
an omitted, `unknown` or `pc` vendor and either Linux environment above.
Rust accepts `i686` and `x86_64` with `unknown` and either environment.
Other inputs, including x32 and an empty field between two hyphens, give
`none`. The [inverse laws](../../../Silmaril/Prelude/Target/Spelling/Thms.lean)
guarantee that `t.render` recovers the exact accepted text and `triple t`
recovers the exact accepted tuple.

The family is supplied explicitly. `IsTarget T` provides `triple` and an
optional family marker. `InFamily T f` certifies the marker. Clang and Rust
can use identical text. Compare `key t` to include the compiler family.
The recognizers preserve the written vendor even if a tool would insert
a default. They model selected names, without checking the installed compiler,
flags, libraries or sysroot. See [Clang cross-compilation](https://clang.llvm.org/docs/CrossCompilation.html#target-triple),
[GNU system types](https://www.gnu.org/software/autoconf/manual/autoconf-2.72/html_node/Specifying-Target-Triplets.html),
[GCC’s configured target](https://gcc.gnu.org/onlinedocs/gcc/Developer-Options.html#index-dumpmachine)
and [Rust platform support](https://doc.rust-lang.org/rustc/platform-support.html).

## Resolving an ABI

`HasTarget abi T` supplies `target abi`. An `ABIFamily T A` resolves targets
to profiles of type `A` and proves `target (resolve t) = t`. In particular,
`ScalarProfile f` keeps the full target. A low-priority `ABI.Aligned`
instance delegates to `t.scalar`, so aggregate types can use their own
instances to lay out members with the full profile.
Both 32-bit architectures select `i386SysV`. The 64-bit
architecture selects `x86_64SysV`. These [scalar tables](scalar-abis.md)
describe ordinary field storage. Shared storage gives no guarantee of
calling convention or link compatibility.

Instance search can use `gcc64.scalar`, a resolved profile, or `triple gcc64`
as an index. Use `abbrev` for additional named profiles when an instance
exists only at a particular table. For a goal indexed by `canon Triple t`
or the raw category arrow, use `change` to expose `triple t` before
`infer_instance`.

Save this example as `TargetDemo.lean`.

```lean
module

import Silmaril.Prelude.Target.Thms
meta import Silmaril.Prelude.Target.Thms

open Silmaril Silmaril.Target

def showLayout (f : Family) (name : String) : IO Unit := do
  let some t := parse? f name | IO.println "unsupported"
  let p : ScalarProfile f := ABIFamily.resolve t
  let (size, align) := ABI.layout p ScalarABI.CScalar.double
  IO.println s!"{(target p).render}  {size}  {align}"

public def main : IO Unit := do
  showLayout .clang "x86_64-pc-linux-gnu"
  showLayout .gcc "i686-linux-gnu"
  showLayout .rust "i686-unknown-linux-musl"
  showLayout .rust "x86_64-linux-gnu"
```

```sh
lake build --wfail Silmaril.Prelude.Target.Thms
lake env lean -DwarningAsError=true --run TargetDemo.lean
```

The last two numbers are the size and alignment of C double in bytes.

```text
x86_64-pc-linux-gnu  8  8
i686-linux-gnu  8  4
i686-unknown-linux-musl  8  4
unsupported
```

## Image categories

Import [Target.Category.Thms](../../../Silmaril/Prelude/Target/Category/Thms.lean)
for the [Image categories](value-images.md). `Obj.toRoot (Obj.of T)` maps
to `Obj.root`, the terminal raw triple object. For `h : (Obj.of T).obj.carrier`
you can use `triple h` and, given `InFamily T f`, `key h`. The root has no
family. Within `Supported f`, `linuxIso f` identifies the concrete targets
with the subtype of supported triples, so `linux f` is terminal there.

`normalize f` maps spelling states to optional targets. It preserves and
reflects membership, including the empty image of an unsupported spelling.
In contrast, `toScalar f` preserves membership in a relation that can
contain several triples for one table. For example, both Linux environments
occur at `x86_64SysV`. The Linux relation is empty at `win64`.

Build the [examples](../../../Silmaril/Prelude/Target/Examples.lean), audit
transitive axioms and replay the examples with their imports.

```sh
lake build --wfail Silmaril.Prelude.Target.Axioms
lake env leanchecker --fresh Silmaril.Prelude.Target.Examples
```
