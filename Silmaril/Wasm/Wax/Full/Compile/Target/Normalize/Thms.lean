module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs

public section

/-! # Target normalization: properties

Normalization keeps every index space (so indices in the module stay meaningful) and
reaches a fixed point after one step.
-/

namespace Silmaril.Wasm.Wax.Full.Target

theorem Module.flatImports_ungroupImports (m : Module) :
    m.ungroupImports.flatImports = m.flatImports := by
  simp [ungroupImports, flatImports, ImportEntry.flatten, List.flatMap_map]

theorem Module.flatImports_eraseMetadata (m : Module) :
    m.eraseMetadata.flatImports = m.flatImports := rfl

/-- The payload has the same imports, in the same order, as the module. -/
theorem Module.flatImports_payload (m : Module) : m.payload.flatImports = m.flatImports := by
  rw [payload, flatImports_ungroupImports, flatImports_eraseMetadata]

/-- The payload has the same function index space (and so the same type of every
function index). -/
theorem Module.funcTypes_payload (m : Module) : m.payload.funcTypes = m.funcTypes := by
  simp only [funcTypes, funcImportTypes, flatImports_payload]; rfl

theorem Module.typeList_payload (m : Module) : m.payload.typeList = m.typeList := rfl

theorem Module.ungroupImports_idem (m : Module) :
    m.ungroupImports.ungroupImports = m.ungroupImports := by
  have h := flatImports_ungroupImports m
  unfold ungroupImports at h ⊢
  rw [h]

end Silmaril.Wasm.Wax.Full.Target
