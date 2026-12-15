module

public import Silmaril.Prelude.CLayout.Thms
public import Silmaril.Prelude.RustLayout.Defs
public import Silmaril.Prelude.Target.Thms

/-! # Target profiles and checked allocation layouts -/

public section
namespace Silmaril.CLayout

variable {ι : Type} {n : Nat}

/-- The standard compiler profile delegates leaf storage to its source table. -/
theorem Record.target_layout {f : Target.Family} (r : Record ι n) (p : Target.ScalarProfile f)
    [ABI.Aligned p.source.scalar ι] : r.layout p = r.layout p.source.scalar :=
  r.layout_congr (fun i => p.layout_eq i)

/-- Check the complete object against the selected allocator's bounds. -/
theorem Record.rust_field {A : Type} (r : Record ι n) (abi : A) [ABI.Aligned abi ι]
    (t : ScalarABI.Target) :
    RustLayout.ofABI? t abi r.ty = RustLayout.ofField? t (r.layout abi).field := rfl

/-- Both conversions give the same result, including failure on overflow. -/
theorem Layout.rust_plan {α : Type} (l : Layout n) (t : ScalarABI.Target) (p : ABI.Plan α)
    (h : l.kind = .struct) (e : l.fields = p.fields) :
    RustLayout.ofField? t l.field = RustLayout.ofPlan? t p true := by
  simp only [RustLayout.ofField?, Layout.field, RustLayout.ofPlan?, l.plan_size p h e,
    l.plan_alignment p e]

end Silmaril.CLayout
