module

public import Silmaril.Elf.CAbi.EntryHeader.Reflect.Defs
public import Silmaril.Prelude.PointerMeta.Full

@[expose] public section
namespace Silmaril.Elf.CAbi.EntryHeader

open ScalarABI (Target CScalar)

@[instance_reducible] def Word.evidence (wide : Bool) : HasPointerInfo (Word wide) := by
  cases wide <;> infer_instance

instance (k : Kind) : PointerMeta.Children (Checked k) where
  child _ f := Word.evidence (k.wide f)
  policy := .payloads

instance (abi : Target) (k : Kind) : PointerMeta.FullIn abi (Checked k) CScalar where
  agrees := by cases k <;> cases abi <;> decide +kernel

instance (k : Kind) : PointerMeta.Full (Checked k) CScalar :=
  ⟨PointerMeta.FullIn.agrees (abi := Target.x86_64SysV) (T := Checked k)⟩

theorem Checked.pointerFree (k : Kind) : PointerFree (Checked k) := by
  cases k <;> decide +kernel

end Silmaril.Elf.CAbi.EntryHeader
