module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Payload
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Core
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Suffix

public section

/-! # Preserving slots across import and export schedules

All comparisons are ordered. In particular the theorem about `spaces` preserves
anonymous slots, duplicate bindings and lookup failures in each namespace.
-/

namespace Silmaril.Wasm.Wax.Full.ImportSchedule

open Target

/-- Equal layouts compose with arbitrary surrounding fields. -/
theorem layout_context {xs ys : List Text.ModuleField} (h : layout xs = layout ys)
    (pre post : List Text.ModuleField) :
    layout (pre ++ xs ++ post) = layout (pre ++ ys ++ post) := by
  unfold layout at *
  simp only [List.flatMap_append, h]

/-- A group and the individual imports it replaces have the same layout
regardless of the inline export names on the individual imports. -/
theorem layout_group (host : String) (items : List (String × Option String × Text.ImportDesc))
    (ex : String → Option String → Text.ImportDesc → List String) :
    layout [.importGroup1 host items] =
      layout (items.map fun (n, id, d) => .import_ host n id d (ex n id d)) := by
  simp [layout, declarations, List.flatMap_map, ← List.map_eq_flatMap]

/-- The imported descriptors are processed in exactly the same order.
Consequently all per-kind import counts and type-use transitions agree. -/
theorem imports_eq {xs ys : List Text.ModuleField} (h : layout xs = layout ys) :
    imports xs = imports ys := by
  rw [← Proofs.Wasm.Wax.Full.ImportSchedule.imports_layout xs, h,
    Proofs.Wasm.Wax.Full.ImportSchedule.imports_layout]

/-- Preserves every absolute slot, including the slots of definitions after imports. -/
theorem spaces_eq {xs ys : List Text.ModuleField} (h : layout xs = layout ys) :
    Resolve.spaces xs = Resolve.spaces ys := by
  rw [← Proofs.Wasm.Wax.Full.ImportSchedule.spaces_layout xs, h,
    Proofs.Wasm.Wax.Full.ImportSchedule.spaces_layout]

/-- Preserves the starting type table, including the eligible explicit signatures. -/
theorem explicitTypes_eq (env : Resolve.Env) {xs ys : List Text.ModuleField}
    (h : layout xs = layout ys) :
    Resolve.explicitTypes env xs = Resolve.explicitTypes env ys := by
  rw [← Proofs.Wasm.Wax.Full.ImportSchedule.explicitTypes_layout env xs, h,
    Proofs.Wasm.Wax.Full.ImportSchedule.explicitTypes_layout]

theorem funcDecls_eq {xs ys : List Text.ModuleField} (h : layout xs = layout ys) :
    Resolve.funcDecls xs = Resolve.funcDecls ys := by
  rw [← Proofs.Wasm.Wax.Full.ImportSchedule.funcDecls_layout xs, h,
    Proofs.Wasm.Wax.Full.ImportSchedule.funcDecls_layout]

/-- Only uniqueness in the selected space matters. The prefix length includes
anonymous bindings and imports of this kind. -/
theorem resolve_slot (sp : Resolve.Space) (what s : String) (pre post : List (Option String))
    (h : sp.toList = pre ++ some s :: post) (hl : some s ∉ pre) (hr : some s ∉ post) :
    sp.resolve what (.id s) = .ok pre.length :=
  Proofs.Wasm.Wax.Full.ImportSchedule.resolve_slot sp what s pre post h hl hr

/-- WAX's two collection passes see exactly the same bindings, synthesized
function types and recursion groups. Failures agree as well. -/
theorem collectEnv_eq {xs ys : List (Located (ModuleField Loc))}
    (h : sourceLayout xs = sourceLayout ys) :
    Lower.collectEnv xs = Lower.collectEnv ys := by
  rw [← Proofs.Wasm.Wax.Full.ImportSchedule.collectEnv_layout xs, h,
    Proofs.Wasm.Wax.Full.ImportSchedule.collectEnv_layout]

theorem layout_idempotent (fs : List Text.ModuleField) : layout (layout fs) = layout fs :=
  Proofs.Wasm.Wax.Full.ImportSchedule.layout_idempotent fs

/-- Check the export prefix alone in the *full* environment, so forward
references keep their absolute slots. An arbitrary private suffix, including
mixed scalar and void function definitions, contributes no exports. -/
theorem scheduled_append_layout (env : Resolve.Env) (pre post : List Text.ModuleField)
    (es : List Target.Export) :
    Scheduled env (pre ++ layout post) es ↔ Scheduled env pre es :=
  Proofs.Wasm.Wax.Full.ImportSchedule.scheduled_append_layout env pre post es

/-- Only the reference run needs a resolution proof. The second schedule can
reorder, rename, add or remove exports. Its payload agrees in every other
field, including code and all implicit types. -/
theorem resolve_of_schedule {a b : Resolve.Options} {x y u v : Text.Module}
    {env : Resolve.Env} {o : Output} {es : List Target.Export}
    (hx : SugarExpand.expandChecked x = .ok u) (hy : SugarExpand.expandChecked y = .ok v)
    (hl : layout (Resolve.prepared a u).fields = layout (Resolve.prepared b v).fields)
    (he : Resolve.spaces (Resolve.prepared a u).fields = .ok env)
    (hr : Resolve.module_ a x = .ok o)
    (hs : Scheduled env (Resolve.prepared b v).fields es) :
    ∃ o', Resolve.module_ b y = .ok o' ∧ o'.payload = { o.payload with exports := es } :=
  Proofs.Wasm.Wax.Full.ImportSchedule.resolve_of_schedule hx hy hl he hr hs

/-- If the reference projects to Core, a witness in the desired Core order
suffices to preserve the entire Core module with just that export list
substituted. The table-initializer layout is unchanged. Encoding groups and
metadata are outside the conclusion. -/
theorem core_of_schedule {a b : Resolve.Options} {x y u v : Text.Module}
    {env : Resolve.Env} {o : Output} {m : Wasm.Module} {l : Bridge.Layout}
    {es : List Wasm.Export}
    (hx : SugarExpand.expandChecked x = .ok u) (hy : SugarExpand.expandChecked y = .ok v)
    (hl : layout (Resolve.prepared a u).fields = layout (Resolve.prepared b v).fields)
    (he : Resolve.spaces (Resolve.prepared a u).fields = .ok env)
    (hr : Resolve.module_ a x = .ok o)
    (hc : Bridge.toCoreModule o.payload = .ok (m, l))
    (hs : Scheduled env (Resolve.prepared b v).fields (es.map Bridge.toTargetExport)) :
    ∃ o', Resolve.module_ b y = .ok o' ∧
      Bridge.toCoreModule o'.payload = .ok ({ m with exports := es }, l) := by
  obtain ⟨o', hr', hp⟩ := resolve_of_schedule hx hy hl he hr hs
  exact ⟨o', hr', hp ▸ Proofs.Wasm.Wax.Full.ImportSchedule.core_exports hc es⟩

/-- A schedule for the prefix recovers the desired Core with arbitrary private
bodies. The reference may have a different export order. -/
theorem core_of_prefix_schedule {a b : Resolve.Options} {x y u v : Text.Module} {env : Resolve.Env}
    {o : Output} {desired : Wasm.Module} {l : Bridge.Layout} {old : List Wasm.Export}
    {plain compact defs : List Text.ModuleField}
    (hx : SugarExpand.expandChecked x = .ok u) (hy : SugarExpand.expandChecked y = .ok v)
    (hu : (Resolve.prepared a u).fields = plain ++ layout defs)
    (hv : (Resolve.prepared b v).fields = compact ++ layout defs)
    (hl : layout plain = layout compact) (he : Resolve.spaces (plain ++ layout defs) = .ok env)
    (hr : Resolve.module_ a x = .ok o)
    (hc : Bridge.toCoreModule o.payload = .ok ({ desired with exports := old }, l))
    (hs : Scheduled env compact (desired.exports.map Bridge.toTargetExport)) :
    ∃ o', Resolve.module_ b y = .ok o' ∧ Bridge.toCoreModule o'.payload = .ok (desired, l) := by
  have both := layout_context hl [] (layout defs)
  have sched := (scheduled_append_layout env compact defs _).mpr hs
  exact core_of_schedule (m := { desired with exports := old }) (es := desired.exports)
    hx hy (by simpa [hu, hv] using both) (hu ▸ he) hr hc (hv ▸ sched)

end Silmaril.Wasm.Wax.Full.ImportSchedule
