module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs
import Silmaril.Machine.MemInterface.V2.Fence.Defs

/-!
# Typed classification of V2 memory commands as Cerberus RC11 forms

This file defines the bridge between the **shared generic Sail V2 memory
interface** (`Silmaril.Machine.MemInterface.V2`) and the **Cerberus BMC
concrete RC11 candidate classification** (`Silmaril.Cerberus.Bmc.ConcreteRC11`).

## What this is

An `OrdinaryCompletion cfg` packages a successfully completed **ordinary** Sail
V2 command — a `V2.Cmd.read`, a `V2.Cmd.write`, or a `V2.Cmd.barrier` — with
the two externally-supplied pieces of C-semantics annotation needed to produce a
`Form` for the Cerberus candidate checker:

* `order : Order` — the C memory-order annotation for the access, supplied
  externally by the C-to-V2 translation.  For barriers, `order` is derived
  through a caller-supplied fence-kind projection (see `barrierOrder`).
* `fenceProj : cfg.barrier → Order` — an **explicit projection** from the
  architecture-specific fence kind to a C `Order`.  Used only for
  `V2.Cmd.barrier`; not consulted for reads or writes.

`OrdinaryCompletion.form` turns these into a `ConcreteRC11.Form`:

| V2 command          | Form          |
|---------------------|---------------|
| `Cmd.read _ _ _`    | `Form.load order`        |
| `Cmd.write _ _ _ _ _` | `Form.store order`     |
| `Cmd.barrier k`     | `Form.fence (fenceProj k)` |

## What this is not

* **No x86-TSO = RC11 claim.**  The x86 instance fields (`X86AccessDescriptor`,
  `x86Config`) are not mentioned here; callers supply the order annotation.
* **No arbitrary x86 AccessType-to-C-Order defaults.**  `fenceProj` is an
  explicit, caller-supplied parameter.
* **No decoding of locked RMW.**  `V2.Cmd` does not have a locked-RMW
  constructor; a locked read-modify-write is a *pair* of V2 outcomes in the Sail
  model, not a single `V2.Cmd.read` or `V2.Cmd.write`.  `OrdinaryCompletion`
  wraps individual commands and therefore cannot accidentally represent a locked
  RMW as an ordinary V2 access.
* **No po, rf, co claims.**  Candidate structure — raw program order, reads-from,
  coherence order, matching / range / address / guards — is supplied by the
  `Candidate` unchanged; this bridge only classifies the `Form` of a single event.
* **No overlap with the SC/TSO model bridge or dialect.**  Those live under
  `Machine`; this module is a Cerberus-side leaf.

## Fence-kind renaming compatibility

`fenceHom_form_eq` states that if two fence-kind projections agree on the image
of an injective renaming `ρ : FenceKind.Hom K K'`, then the `Form` produced from
a barrier `k : K` under `proj` equals the `Form` produced from the renamed barrier
`ρ k : K'` under the composed projection.  This lets callers use the
`Fence.fenceFunctor` morphism without re-proving form equality.
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11.V2

open Machine.MemInterface.V2 (Config Cmd)
open Machine.MemInterface.FenceKind (FenceKindCat)

/-! ## Ordinary V2 completion -/

/-- A successfully completed **ordinary** Sail V2 command together with its
externally-supplied C memory-order annotation and fence-kind-to-order projection.

`cmd` is restricted to `Cmd.read`, `Cmd.write`, and `Cmd.barrier`; this is
already the full inductive, so there is no additional well-formedness guard.
The `order` field holds the C memory-order for reads and writes.  For barriers
`order` is ignored; use `barrierOrder` to get the effective C order. -/
structure OrdinaryCompletion (cfg : Config) where
  /-- The completed Sail V2 command. -/
  cmd : Cmd cfg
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

The `order` field is used for the C memory-order on reads and writes.
Barrier order comes exclusively from `fenceProj`, never from `oc.order`.
No x86-specific defaults are applied; both `order` and `fenceProj` are
caller-supplied. -/
def OrdinaryCompletion.form {cfg : Config} (oc : OrdinaryCompletion cfg) : Form :=
  match oc.cmd with
  | .read _ _ _        => .load oc.order
  | .write _ _ _ _ _   => .store oc.order
  | .barrier k         => .fence (oc.fenceProj k)

/-- Convenience: wrap the `Form` in an `Event` with a supplied thread tag. -/
def OrdinaryCompletion.event {cfg : Config} (oc : OrdinaryCompletion cfg)
    (thread : Thread) : Event :=
  ⟨thread, oc.form⟩

/-! ## Fence-kind renaming -/

/-- Given an injective fence-kind renaming `ρ : K ⟶ K'` and a projection
`proj' : K' → Order`, compose them to get a projection `K → Order` such that
a barrier `k : K` and its renamed image `ρ k : K'` produce the same `Order`. -/
def compFenceProj {K K' : FenceKindCat} (ρ : K ⟶ K')
    (proj' : K' → Order) : K → Order :=
  proj' ∘ ρ.fn

end Silmaril.Cerberus.Bmc.ConcreteRC11.V2
