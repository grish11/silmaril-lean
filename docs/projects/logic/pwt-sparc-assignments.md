# SPARC While assignments as PwT queries

For `x := 7; y := x` at distinct locations, SPARC TSO permits only the
read/write label pair `(7, 7)`. Complete PwT results with a single read
and **no dependency from that read to the observed write** give exactly
the same pair. Requiring the dependency also admits `(9, 9)`. The
[quotation regression][test] proves agreement, the extra result and a
finite SPARC execution.

```lean
module
import Silmaril.Logic.PwTInstitution.Sparc.Thms
import Silmaril.Semantics.SparcTso.Quotation.Defs

open Silmaril.Semantics Silmaril.Logic.PwTInstitution
open scoped Silmaril.Semantics.While

def copyQuery (α : PwT.ThreadId) (x y : PwT.Loc) (r : PwT.Reg) :
    Option (Deep.Sentence concrete) :=
  (Sparc.decode (fun _ => r) while%[loc(x) := 7; loc(y) := loc(x)]).map (Sparc.query α)
```

The argument type of `Sparc.decode` selects the SPARC integer command tree.
In [WHILE quotation](../systems/while-quotation.md), `loc(x)` uses the
typed Lean location. This keeps the integer literals intact until the
decoder checks their byte range.

## Translation

[The decoder][defs] accepts skip, byte literal stores, copies, sequence
and parallel composition. It checks the literal against its `UInt8`
round trip and rejects other syntax. SPARC uses `Int`, PwT uses `Nat`,
and both use positive location IDs here. The caller supplies scratch
registers by tree path. The example needs one. The decoder does not
check freshness in larger programs.

`decode_sound` and `decode_program` characterize the accepted While
syntax exactly. Projecting to While erases scratch names. `decode_rename`,
`rename_source` and `rename_command` commute with the separate location
and register maps of the [deep institution](pwt-deep-institution.md).
The copy lowers to a relaxed load followed by a relaxed store, keeping
the initializer outside that pair. No reassociation is used.

A SPARC variable occurrence contributes a read event. A PwT term can
read a register, and local assignment produces no store (`assign_no_store`).
`read_value_iff` requires the chosen value to match the scratch register.
For a snapshot with a matched byte input, `snapshot_add_iff` proves that
adding a byte constant agrees with integer addition exactly below 256.
This value test does not translate binary expression effects. SPARC
operands can read independently and in parallel.

## Three different observations

See the [theorem statements][thms].

* `put_agrees` and `initialized_agrees` compare label existence. SPARC
  uses §3.2 program orders admitting a Def. 2.3 TSO-consistent order
  from any given partial memory. PwT uses complete results of the
  fixed-location Coq rules at the canonical binding. `copyModels`
  selects one read name, a destination write and a dependency bit.
  `initialized_gap` characterizes every extra PwT pair at distinct
  locations. Its two natural values must agree, differ from the
  initializer, and have the dependency. TSO's Va/Vb select the only
  source write. The initializer in program order rules out Vc.
* `initialized_buffered` exhibits a §3.3 closed-buffer pomset whose
  linearization reads the pending initializer before both FIFO flushes.
* `put_exec` and `initialized_exec` construct §3.4 finite executions
  with a flush after each assignment. Both locations start allocated
  with arbitrary integers and empty buffer slots. `initialized_phase_of_pwt`
  realizes the admitted edge-free values as endpoint globals of a
  single §3.6 phase. This is a separate witness from the forwarding trace.

The exact comparison concerns the specified label filters. Execution
results are existence theorems. There is no identification of dependencies
with TSO order, no sequential consistency premise, and no compositional
equivalence claim for parallel programs, loops or the draft PwT rules.

## Sources and checks

[Kavanagh and Brookes, v4](https://arxiv.org/abs/1711.00931v4) and the
[pinned While inventory](../systems/sparc-tso-while.md) give the SPARC
rules. See the [Coq semantics](https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v),
[frontend inventory](../systems/pwt-frontend.md) and [PwT copy criterion][copy].

```sh
make check CHECK_TARGETS='+Silmaril.Logic.PwTInstitution.Sparc.Thms +Silmaril.Proofs.Logic.PwTInstitution.Sparc.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.PwTInstitution.Sparc.Examples
```

[defs]: ../../../Silmaril/Logic/PwTInstitution/Sparc/Defs.lean
[thms]: ../../../Silmaril/Logic/PwTInstitution/Sparc/Thms.lean
[test]: ../../../Silmaril/Proofs/Logic/PwTInstitution/Sparc/Examples.lean
[copy]: ../../../Silmaril/Semantics/PwT/Copy/Thms.lean
