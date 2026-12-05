module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs

public section

/-! # Target normalization: properties

Normalization keeps every index space, so indices in the module keep their meaning.
-/

namespace Silmaril.Wasm.Wax.Full.Target

theorem Module.imports_normalize (m : Module) : m.normalize.imports = m.imports := rfl

theorem Module.funcTypes_normalize (m : Module) : m.normalize.funcTypes = m.funcTypes := rfl

theorem Module.typeList_length_normalize (m : Module) :
    m.normalize.typeList.length = m.typeList.length := by
  simp [normalize, typeList, RecType.eraseNames, Function.comp_def]

theorem Module.code_length_normalize (m : Module) :
    m.normalize.code.length = m.code.length := by
  simp [normalize]

theorem Module.exports_normalize (m : Module) : m.normalize.exports = m.exports := rfl

end Silmaril.Wasm.Wax.Full.Target
