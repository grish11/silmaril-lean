module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs
import Silmaril.Machine.MemInterface.V2.Fence.Defs

/-!
# Typed classification of V2 memory commands as Cerberus RC11 forms

This file defines the bridge between the **shared generic Sail V2 memory
interface** (`Silmaril.Machine.MemInterface.V2`) and the **Cerberus BMC
concrete RC11 candidate classification** (`Silmaril.Cerberus.Bmc.ConcreteRC11`).

## What this is

An `OrdinaryCompletion cfg` packages:

1. **A completed Sail V2 command** (`cmd : Cmd cfg`).

2. **Witnessed successful reply** (`successReply : SuccessReply cfg cmd`).
   `SuccessReply` is the *success-only* projection of `V2.Reply`: it holds a
   `ReadResult n nt` for reads and `Unit` for writes and barriers.  The abort
   alternative of `Except abort` is not representable here, so it is
   structurally impossible to construct an `OrdinaryCompletion` for an aborted
   read or write.

3. **Caller-supplied ordinariness flag** (`isOrdinary : Bool`).  Nothing in
   this type checks whether `cmd`'s access descriptor is an atomic-half marker
   (e.g. the x86 `atomicReadAcc` / `atomicWriteAcc` constructors).  The caller
   must inspect the access descriptor and set `isOrdinary` accordingly.  A
   caller that sets `isOrdinary := true` on an atomic-half access is incorrect;
   this structure cannot detect that mistake.  The flag is explicit so that
   downstream code can condition on it and so it cannot be silently discarded.

4. **Externally supplied C memory-order annotation** (`order : Order`) for the
   read or write, and an **explicit fence-kind-to-order projection**
   (`fenceProj : cfg.barrier → Order`) for barriers.

`OrdinaryCompletion.form` maps the command to a `ConcreteRC11.Form`:

| V2 command              | Form                   |
|-------------------------|------------------------|
| `Cmd.read _ _ _`        | `Form.load order`      |
| `Cmd.write _ _ _ _ _`   | `Form.store order`     |
| `Cmd.barrier k`         | `Form.fence (fenceProj k)` |

`form` is a total function defined for all completions.  Its result is
meaningful as an *ordinary* Cerberus event only when `isOrdinary = true`;
see `OrdinaryCompletion.form_ok`.

## What this is not

* **No x86-TSO = RC11 claim.**  The x86 instance fields (`X86AccessDescriptor`,
  `x86Config`) are not mentioned here; callers supply the order annotation.
* **No arbitrary x86 AccessType-to-C-Order defaults.**  `fenceProj` is an
  explicit, caller-supplied parameter.
* **No silent decoding of atomic-half RMW as ordinary.**  `V2.Cmd` has no
  locked-RMW constructor, but reads and writes can carry atomic-half access
  descriptors in their `MemRequest.accessKind` field.  `isOrdinary` is the
  explicit guard; callers must check the access descriptor.
* **No po, rf, co claims.**  Candidate structure — raw program order, reads-from,
  coherence order, matching / range / address / guards — is supplied by the
  `Candidate` unchanged; this bridge only classifies the `Form` of a single event.
* **No overlap with the SC/TSO model bridge or dialect.**  Those live under
  `Machine`; this module is a Cerberus-side leaf.

## Fence-kind renaming compatibility

`compFenceProj` composes a `FenceKindCat.Hom` renaming with a target projection.
`Thms.lean` proves that the barrier form under the composed projection equals the
barrier form under the target projection applied to the renamed barrier, so callers
can use `Fence.fenceFunctor` morphisms without reproving form equality.
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11.V2

open Machine.MemInterface.V2 (Config Cmd ReadResult)
open Machine.MemInterface.FenceKind (FenceKindCat)

/-! ## Success-only reply type -/

/-- The success-only reply for a completed V2 command.

This is the *success branch* of `V2.Reply`: the abort alternative is not
representable here.  The type witnesses that the command actually returned data
rather than aborting:

| command                 | `SuccessReply`          | V2.Reply (for reference)              |
|-------------------------|-------------------------|---------------------------------------|
| `read n nt _`           | `ReadResult n nt`       | `Except cfg.abort (ReadResult n nt)`  |
| `write _ _ _ _ _`       | `Unit`                  | `Except cfg.abort Unit`               |
| `barrier _`             | `Unit`                  | `Unit`                                |

Callers construct a `SuccessReply` by taking the `Except.ok` branch of
a `V2.Reply` for reads/writes, or trivially for barriers. -/
def SuccessReply (cfg : Config) : Cmd cfg → Type
  | .read  n nt _      => ReadResult n nt
  | .write _ _ _ _ _   => Unit
  | .barrier _         => Unit

/-! ## Ordinary V2 completion -/

/-- A successfully completed V2 command with a caller-supplied ordinariness
annotation and C memory-order annotation.

## Witnessed completion

`successReply` holds the actual successful reply data.  It is structurally
impossible to place an abort reply in this field.

## Caller-supplied ordinariness

`isOrdinary` **must be set by the caller** after inspecting the access
descriptor (`cmd`'s `MemRequest.accessKind`).  Nothing in this type enforces
that the access is ordinary (non-atomic-half).  A caller that sets
`isOrdinary := true` on an atomic-half V2 read or write is incorrect; that
mistake is not detectable here.  The field is explicit so that downstream code
can condition on it.

## C memory-order annotation

`order` is the externally supplied C memory-order for reads and writes.
`fenceProj` is the externally supplied fence-kind-to-C-order projection for
barriers.  Neither is derived from the access descriptor; both must be
provided by the caller. -/
structure OrdinaryCompletion (cfg : Config) where
  /-- The completed Sail V2 command. -/
  cmd : Cmd cfg
  /-- Witnesses the successful reply: `ReadResult` for reads, `Unit` for
  writes and barriers.  Structurally impossible to represent an abort. -/
  successReply : SuccessReply cfg cmd
  /-- **Caller-supplied.** `true` iff the caller has verified that
  `cmd`'s access descriptor is an ordinary (non-atomic-half) access.
  This flag is not checked by `form`; callers must condition on it. -/
  isOrdinary : Bool
  /-- Externally supplied C memory-order annotation for read/write events. -/
  order : Order
  /-- Explicit fence-kind-to-C-order projection for barrier events. -/
  fenceProj : cfg.barrier → Order

/-- The C order for a barrier event: `fenceProj k` where `k` is the fence kind.
Not the same as `oc.order`, which is the read/write annotation field. -/
def OrdinaryCompletion.barrierOrder {cfg : Config} (oc : OrdinaryCompletion cfg)
    (k : cfg.barrier) : Order :=
  oc.fenceProj k

/-- Map an `OrdinaryCompletion` to the corresponding `ConcreteRC11.Form`.

The mapping is:
- `Cmd.read`    → `Form.load oc.order`
- `Cmd.write`   → `Form.store oc.order`
- `Cmd.barrier k` → `Form.fence (oc.fenceProj k)`

This is a **total** function: it is defined for all completions regardless of
`oc.isOrdinary`.  The resulting `Form` is meaningful as an *ordinary* Cerberus
event only when `oc.isOrdinary = true`; callers must gate on this flag. -/
def OrdinaryCompletion.form {cfg : Config} (oc : OrdinaryCompletion cfg) : Form :=
  match oc.cmd with
  | .read _ _ _        => .load oc.order
  | .write _ _ _ _ _   => .store oc.order
  | .barrier k         => .fence (oc.fenceProj k)

/-- `form` produces a meaningful ordinary Cerberus event exactly when
`isOrdinary = true`.  This is a documentation lemma: the type does not enforce
ordinariness; the caller must check the access descriptor and set this flag. -/
abbrev OrdinaryCompletion.form_ok {cfg : Config} (oc : OrdinaryCompletion cfg) : Prop :=
  oc.isOrdinary = true

/-- Convenience: wrap the `Form` in an `Event` with a supplied thread tag. -/
def OrdinaryCompletion.event {cfg : Config} (oc : OrdinaryCompletion cfg)
    (thread : Thread) : Event :=
  ⟨thread, oc.form⟩

/-! ## Fence-kind renaming -/

/-- Given an injective fence-kind renaming `ρ : K ⟶ K'` and a projection
`proj' : K' → Order`, compose them to get a projection `K → Order` such that
a barrier `k : K` and its renamed image `ρ.fn k : K'` produce the same `Order`. -/
def compFenceProj {K K' : FenceKindCat} (ρ : K ⟶ K')
    (proj' : K' → Order) : K → Order :=
  proj' ∘ ρ.fn

end Silmaril.Cerberus.Bmc.ConcreteRC11.V2
