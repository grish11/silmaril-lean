module

import Silmaril.Prelude.ScalarABI.Thms
import Silmaril.Prelude.ABI.Placement.Thms

/-! Scalar layout puns and ordered, tagged records. -/

namespace Silmaril.ScalarABI

open Target

example : ABI.SameSize i386SysV Scalar.i64 x86_64SysV Scalar.i64 := rfl
example : ¬ ABI.SameLayout i386SysV Scalar.i64 x86_64SysV Scalar.i64 := by decide
example : ABI.SameLayout i386SysV CScalar.long win64 CScalar.long := rfl
example : ¬ ABI.SameLayout i386SysV CScalar.pointer win64 CScalar.pointer := by decide
example : ABI.SameLayout x86_64SysV CScalar.pointer win64 CScalar.pointer := rfl
example : ¬ ABI.SameLayout x86_64SysV CScalar.long win64 CScalar.long := by decide
example : ABI.PreservesSize i386SysV x86_64SysV (id : Scalar → Scalar) := inferInstance
example : ABI.PreservesLayout x86_64SysV win64 (id : Scalar → Scalar) := inferInstance
example : ABI.PreservesLayout i386SysV i386SysV RustScalar.number := inferInstance
example : ¬ ABI.PreservesLayout x86_64SysV win64 (id : CScalar → CScalar) := by
  intro h
  exact (by decide : ¬ ABI.SameSize x86_64SysV CScalar.long win64 CScalar.long) (h.sameSize .long)

example (ks : List Scalar) : (ABI.dense i386SysV ks).SameGeometry (ABI.dense x86_64SysV ks) := by
  simpa using ABI.dense_map (a := i386SysV) (b := x86_64SysV) id ks

example (t : Target) (ks : List Scalar) :
    (ABI.natural t ks).SameGeometry (ABI.natural t (ks.map RustScalar.number)) :=
  ABI.natural_map RustScalar.number ks

-- Equal byte parameters leave the original type tags intact.
private def tags : List CScalar := [.int, .unsignedInt, .float]
example : (ABI.natural win64 tags).rows.map Prod.fst = tags := rfl
example : (ABI.natural win64 tags).fields.map (·.toPair) = [(4, 4), (4, 4), (4, 4)] := rfl

private def fields : List CScalar := [.char, .long, .char]
private def lp := ABI.natural x86_64SysV fields
private def llp := ABI.natural win64 fields
private def packed := ABI.dense x86_64SysV fields

example : lp.spans = [⟨0, 1⟩, ⟨8, 8⟩, ⟨16, 1⟩] := rfl
example : lp.padding true = [⟨1, 7⟩, ⟨17, 7⟩] := by decide +kernel
example : (lp.endOffset false, lp.endOffset true) = (17, 24) := by decide +kernel
example : llp.spans = [⟨0, 1⟩, ⟨4, 4⟩, ⟨8, 1⟩] := rfl
example : llp.endOffset true = 12 := by decide +kernel
example : packed.spans = [⟨0, 1⟩, ⟨1, 8⟩, ⟨9, 1⟩] := rfl
example : (packed.alignment, packed.endOffset true) = (1, 10) := by decide +kernel

example (t : Target) : ABI.layout t (RustScalar.number .i128) = (16, 16) := rfl
example (t : Target) : ABI.layout t (RustScalar.number .u128) = (16, 16) := rfl
example : ABI.SameLayout x86_64SysV CInt128.signed x86_64SysV Scalar.i128 := rfl
example : ABI.SameLayout x86_64SysV CInt128.unsigned x86_64SysV Scalar.u128 := rfl
example : True := by
  fail_if_success have : ABI.HasSize i386SysV CInt128 := inferInstance
  fail_if_success have : ABI.HasSize win64 CInt128 := inferInstance
  trivial

-- Declaration-order Rust struct with #[repr(C)].
private def record : List RustScalar := [.number .i8, .number .i64, .number .u8]
example : (ABI.natural i386SysV record).spans = [⟨0, 1⟩, ⟨4, 8⟩, ⟨12, 1⟩] := rfl
example : (ABI.natural i386SysV record).endOffset true = 16 := by decide +kernel
example : (ABI.natural win64 record).endOffset true = 24 := by decide +kernel
example : ABI.layout win64 RustScalar.usize = (8, 8) := rfl
example : ABI.SameLayout x86_64SysV CScalar.long x86_64SysV (RustScalar.number .i64) := rfl
example : ¬ ABI.SameLayout win64 CScalar.long win64 (RustScalar.number .i64) := by decide

example : ABI.SameLayout WitABI.canonical WitScalar.u64 WasmABI.linearMemory WasmNumeric.i64 := rfl
example : ¬ ABI.SameLayout WitABI.canonical WitScalar.s64 i386SysV Scalar.i64 := by decide
example : (ABI.natural WitABI.canonical [WitScalar.bool, .u64, .char]).endOffset true = 24 :=
  by decide +kernel
example : ABI.layout WasmABI.linearMemory WasmNumeric.f32 = (4, 4) := rfl
example : WasmNumeric.i64.alignLog2 = 3 := rfl
example : True := by
  fail_if_success have : ABI.Aligned WasmABI.linearMemory WitScalar := inferInstance
  trivial

end Silmaril.ScalarABI
