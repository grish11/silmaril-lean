module

public import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Defs
public import Silmaril.Prelude.PointerMeta.Full

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal.Header

open ScalarABI (Target CScalar)

instance : PointerMeta.Children Checked where
  child _ _ := inferInstanceAs (HasPointerInfo UInt32)
  policy := .payloads

instance (abi : Target) : PointerMeta.FullIn abi Checked CScalar where
  agrees := by cases abi <;> decide +kernel

instance : PointerMeta.Full Checked CScalar :=
  ⟨PointerMeta.FullIn.agrees (abi := Target.x86_64SysV) (T := Checked)⟩

theorem Checked.pointerFree : PointerFree Checked := by decide +kernel

end Silmaril.Formats.Sqlite.Wal.Header
