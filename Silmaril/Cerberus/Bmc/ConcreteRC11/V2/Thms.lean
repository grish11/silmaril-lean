module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.V2.Defs

/-!
# Lemmas: V2 ordinary completion → CAT set membership

These lemmas connect the `OrdinaryCompletion.form` mapping to the
`Event.inSet` classification used by the Cerberus RC11 candidate checker.

## Coverage

Three membership lemmas (read, write, fence sets), two non-membership
lemmas (write is not in R; read is not in W), order-set membership for
the read/write case, and fence-kind renaming compatibility.

All are proved by definitional reduction (`simp`, `rfl`, or `decide`);
none uses `sorry`, no new `axiom` is introduced.
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11.V2

open Machine.MemInterface.V2 (Config Cmd MemRequest)
open Machine.MemInterface.FenceKind (FenceKindCat)
open Machine.MemInterface.V2.Fence (BaseConfig)

variable {cfg : Config}

/-! ## CAT R / W / F set membership -/

/-- A V2 `read` command maps to `Form.load`, which lies in the CAT **R** set. -/
theorem inSet_r_of_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, order, fenceProj⟩
    (oc.event thread).inSet .r = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isRead]

/-- A V2 `write` command maps to `Form.store`, which lies in the CAT **W** set. -/
theorem inSet_w_of_write (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.write n nt req data tags, order, fenceProj⟩
    (oc.event thread).inSet .w = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isWrite]

/-- A V2 `barrier k` command maps to `Form.fence`, which lies in the CAT **F** set. -/
theorem inSet_f_of_barrier (k : cfg.barrier)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.barrier k, order, fenceProj⟩
    (oc.event thread).inSet .f = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `read` command is NOT in the CAT **W** set. -/
theorem not_inSet_w_of_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, order, fenceProj⟩
    (oc.event thread).inSet .w = false := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isWrite]

/-- A V2 `write` command is NOT in the CAT **R** set. -/
theorem not_inSet_r_of_write (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.write n nt req data tags, order, fenceProj⟩
    (oc.event thread).inSet .r = false := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isRead]

/-! ## C order-set membership for reads and writes -/

/-- A V2 `read` with `order = .seqCst` lies in the CAT **SC** set. -/
theorem inSet_sc_of_seqCst_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, .seqCst, fenceProj⟩
    (oc.event thread).inSet .sc = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `read` with `order = .acquire` lies in the CAT **ACQ** set. -/
theorem inSet_acq_of_acquire_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, .acquire, fenceProj⟩
    (oc.event thread).inSet .acq = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `write` with `order = .release` lies in the CAT **REL** set. -/
theorem inSet_rel_of_release_write (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.write n nt req data tags, .release, fenceProj⟩
    (oc.event thread).inSet .rel = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 read with `order ≠ .na` lies in the CAT **A** (atomic) set. -/
theorem inSet_a_of_non_na_read (order : Order) (hna : order ≠ .na) (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, order, fenceProj⟩
    (oc.event thread).inSet .a = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order,
        bne_iff_ne, hna]

/-- A V2 `read` with `order = .na` lies in the CAT **NA** (non-atomic) set. -/
theorem inSet_na_of_na_read (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg := ⟨.read n nt req, .na, fenceProj⟩
    (oc.event thread).inSet .na = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-! ## Fence-kind renaming compatibility -/

/-- **Fence-kind renaming compatibility.**

For a `BaseConfig base` and an injective fence-kind renaming `ρ : K ⟶ K'`,
the barrier form under `compFenceProj ρ proj'` at `k` equals the barrier form
under `proj'` at the renamed barrier `ρ.fn k`.  This lets a caller use
`Fence.fenceFunctor` morphisms without reproving form equality. -/
theorem compFenceProj_form_eq (base : BaseConfig) {K K' : FenceKindCat}
    (ρ : K ⟶ K') (proj' : K' → Order) (k : K) (order : Order) :
    (OrdinaryCompletion.form (cfg := base.withBarrier K)
        ⟨.barrier k, order, compFenceProj ρ proj'⟩) =
    (OrdinaryCompletion.form (cfg := base.withBarrier K')
        ⟨.barrier (ρ.fn k), order, proj'⟩) := by
  simp [OrdinaryCompletion.form, compFenceProj]

/-- **Fence-kind renaming: form equality for all barriers.**

Pointwise version of `compFenceProj_form_eq`: the entire barrier mapping under
`compFenceProj ρ proj'` agrees with the renamed mapping under `proj'`. -/
theorem compFenceProj_form_eq_all (base : BaseConfig) {K K' : FenceKindCat}
    (ρ : K ⟶ K') (proj' : K' → Order) (order : Order) :
    ∀ k : K,
      (OrdinaryCompletion.form (cfg := base.withBarrier K)
          ⟨.barrier k, order, compFenceProj ρ proj'⟩) =
      (OrdinaryCompletion.form (cfg := base.withBarrier K')
          ⟨.barrier (ρ.fn k), order, proj'⟩) :=
  fun k => compFenceProj_form_eq base ρ proj' k order

end Silmaril.Cerberus.Bmc.ConcreteRC11.V2
