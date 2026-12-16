module

public import Silmaril.Formats.Sqlite.File.Header.Reflect.Defs
public import Silmaril.Prelude.PointerMeta.Full

/-! Every database-header slot is an array of bytes, including page references. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

instance : PointerMeta.Children Raw where
  child _ f := inferInstanceAs (HasPointerInfo (Vector UInt8 f.width))
  policy := .payloads

instance : PointerMeta.Children Validated where
  child _ f := inferInstanceAs (HasPointerInfo (Vector UInt8 f.width))
  policy := .payloads

theorem pointerFree : PointerFree Raw := by decide +kernel
theorem Validated.pointerFree : PointerFree Validated := by decide +kernel

open ScalarABI (CScalar Target)

instance (abi : Target) : PointerMeta.FullIn abi Raw CScalar where
  agrees := by cases abi <;> decide +kernel

instance : PointerMeta.Full Raw CScalar :=
  ⟨PointerMeta.FullIn.agrees (abi := Target.x86_64SysV) (T := Raw)⟩

instance (abi : Target) : PointerMeta.FullIn abi Validated CScalar where
  agrees := by cases abi <;> decide +kernel

instance : PointerMeta.Full Validated CScalar :=
  ⟨PointerMeta.FullIn.agrees (abi := Target.x86_64SysV) (T := Validated)⟩

end Silmaril.Formats.Sqlite.File.Header.Raw
