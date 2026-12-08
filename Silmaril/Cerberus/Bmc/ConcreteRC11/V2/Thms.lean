module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.V2.Defs

/-!
# Lemmas: V2 ordinary completion → CAT set membership

These lemmas connect `OrdinaryCompletion.form` to the `Event.inSet`
classification used by the Cerberus RC11 candidate checker.

## Coverage

Three membership lemmas (read/write/fence sets), two non-membership lemmas
(read ∉ W, write ∉ R), order-set membership for reads and writes,
fence-kind renaming compatibility, and a `SuccessReply` extraction lemma.

## Scope of the CAT-set lemmas

The `inSet_*` and `not_inSet_*` lemmas prove properties of `form` that hold
for **all** `OrdinaryCompletion` values, regardless of `isOrdinary`.  They say
"V2 reads always map to forms in CAT R", etc.  They do NOT say that the event
is correct to include in an RC11 candidate as an ordinary access; that requires
`oc.form_ok` (i.e. `oc.isOrdinary = true`), which is a caller invariant.

All proofs are definitional (`simp`, `rfl`, or one-line delegation);
no `sorry`, no new `axiom`.
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11.V2

open Machine.MemInterface.V2 (Config Cmd MemRequest ReadResult Reply)
open Machine.MemInterface.FenceKind (FenceKindCat)
open Machine.MemInterface.V2.Fence (BaseConfig)

variable {cfg : Config}

/-! ## SuccessReply extraction -/

/-- Extract a `SuccessReply` for a **read** command from a successful
`V2.Reply`: take the `Except.ok` branch and discard the abort alternative.
Returns `none` when the reply is an abort. -/
def SuccessReply.ofReadReply {n nt : ℕ}
    {req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc}
    (r : Reply cfg (.read n nt req)) :
    Option (SuccessReply cfg (.read n nt req)) :=
  match r with
  | .ok result => some result
  | .error _   => none

/-- A `SuccessReply` for a **write** command is always present: take the
`Except.ok` branch; the abort branch returns `none`. -/
def SuccessReply.ofWriteReply {n nt : ℕ}
    {req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc}
    {data : Fin n → UInt8} {tags : Fin nt → Bool}
    (r : Reply cfg (.write n nt req data tags)) :
    Option (SuccessReply cfg (.write n nt req data tags)) :=
  match r with
  | .ok _ => some ()
  | .error _ => none

/-- A `SuccessReply` for a **barrier** command is trivially available: `V2.Reply`
for a barrier is always `Unit` (barriers do not abort). -/
def SuccessReply.ofBarrierReply {k : cfg.barrier}
    (_ : Reply cfg (.barrier k)) :
    SuccessReply cfg (.barrier k) := ()

/-! ## CAT R / W / F set membership -/

/-- A V2 `read` command maps to `Form.load`, which lies in the CAT **R** set. -/
theorem inSet_r_of_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (isOrd : Bool) (order : Order) (fenceProj : cfg.barrier → Order)
    (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, sr, isOrd, order, fenceProj⟩
    (oc.event thread).inSet .r = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isRead]

/-- A V2 `write` command maps to `Form.store`, which lies in the CAT **W** set. -/
theorem inSet_w_of_write (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (sr : SuccessReply cfg (.write n nt req data tags))
    (isOrd : Bool) (order : Order) (fenceProj : cfg.barrier → Order)
    (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.write n nt req data tags, sr, isOrd, order, fenceProj⟩
    (oc.event thread).inSet .w = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isWrite]

/-- A V2 `barrier k` command maps to `Form.fence`, which lies in the CAT **F** set. -/
theorem inSet_f_of_barrier (k : cfg.barrier)
    (sr : SuccessReply cfg (.barrier k))
    (isOrd : Bool) (order : Order) (fenceProj : cfg.barrier → Order)
    (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.barrier k, sr, isOrd, order, fenceProj⟩
    (oc.event thread).inSet .f = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `read` command is NOT in the CAT **W** set. -/
theorem not_inSet_w_of_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (isOrd : Bool) (order : Order) (fenceProj : cfg.barrier → Order)
    (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, sr, isOrd, order, fenceProj⟩
    (oc.event thread).inSet .w = false := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isWrite]

/-- A V2 `write` command is NOT in the CAT **R** set. -/
theorem not_inSet_r_of_write (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (sr : SuccessReply cfg (.write n nt req data tags))
    (isOrd : Bool) (order : Order) (fenceProj : cfg.barrier → Order)
    (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.write n nt req data tags, sr, isOrd, order, fenceProj⟩
    (oc.event thread).inSet .r = false := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isRead]

/-! ## C order-set membership for reads and writes -/

/-- A V2 `read` with `order = .seqCst` lies in the CAT **SC** set. -/
theorem inSet_sc_of_seqCst_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (isOrd : Bool) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, sr, isOrd, .seqCst, fenceProj⟩
    (oc.event thread).inSet .sc = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `read` with `order = .acquire` lies in the CAT **ACQ** set. -/
theorem inSet_acq_of_acquire_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (isOrd : Bool) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, sr, isOrd, .acquire, fenceProj⟩
    (oc.event thread).inSet .acq = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `write` with `order = .release` lies in the CAT **REL** set. -/
theorem inSet_rel_of_release_write (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (sr : SuccessReply cfg (.write n nt req data tags))
    (isOrd : Bool) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.write n nt req data tags, sr, isOrd, .release, fenceProj⟩
    (oc.event thread).inSet .rel = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 read with `order ≠ .na` lies in the CAT **A** (atomic) set. -/
theorem inSet_a_of_non_na_read (order : Order) (hna : order ≠ .na) (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (isOrd : Bool) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, sr, isOrd, order, fenceProj⟩
    (oc.event thread).inSet .a = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order,
        bne_iff_ne, hna]

/-- A V2 `read` with `order = .na` lies in the CAT **NA** (non-atomic) set. -/
theorem inSet_na_of_na_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (isOrd : Bool) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, sr, isOrd, .na, fenceProj⟩
    (oc.event thread).inSet .na = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-! ## Fence-kind renaming compatibility -/

/-- **Fence-kind renaming compatibility.**

For a `BaseConfig base` and an injective fence-kind renaming `ρ : K ⟶ K'`,
the barrier form under `compFenceProj ρ proj'` at `k` equals the barrier form
under `proj'` at the renamed barrier `ρ.fn k`.  This lets a caller use
`Fence.fenceFunctor` morphisms without reproving form equality. -/
theorem compFenceProj_form_eq (base : BaseConfig) {K K' : FenceKindCat}
    (ρ : K ⟶ K') (proj' : K' → Order) (k : K)
    (sr : SuccessReply (base.withBarrier K) (.barrier k))
    (sr' : SuccessReply (base.withBarrier K') (.barrier (ρ.fn k)))
    (isOrd : Bool) (order : Order) :
    (OrdinaryCompletion.form (cfg := base.withBarrier K)
        ⟨.barrier k, sr, isOrd, order, compFenceProj ρ proj'⟩) =
    (OrdinaryCompletion.form (cfg := base.withBarrier K')
        ⟨.barrier (ρ.fn k), sr', isOrd, order, proj'⟩) := by
  simp [OrdinaryCompletion.form, compFenceProj]

/-- **Fence-kind renaming: form equality for all barriers.** -/
theorem compFenceProj_form_eq_all (base : BaseConfig) {K K' : FenceKindCat}
    (ρ : K ⟶ K') (proj' : K' → Order) (isOrd : Bool) (order : Order) :
    ∀ (k : K)
      (sr  : SuccessReply (base.withBarrier K)  (.barrier k))
      (sr' : SuccessReply (base.withBarrier K') (.barrier (ρ.fn k))),
      (OrdinaryCompletion.form (cfg := base.withBarrier K)
          ⟨.barrier k, sr, isOrd, order, compFenceProj ρ proj'⟩) =
      (OrdinaryCompletion.form (cfg := base.withBarrier K')
          ⟨.barrier (ρ.fn k), sr', isOrd, order, proj'⟩) :=
  fun k sr sr' => compFenceProj_form_eq base ρ proj' k sr sr' isOrd order

end Silmaril.Cerberus.Bmc.ConcreteRC11.V2
