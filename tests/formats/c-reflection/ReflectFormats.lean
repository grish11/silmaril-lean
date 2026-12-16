module

import Silmaril.Prelude.CReflect.Projection
import Silmaril.Formats.Sqlite.ABI.Reflection.Defs
import Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Defs
import Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers
import Silmaril.Elf.CAbi.Header.Reflect.Pointers
import Silmaril.Formats.Compression.Gzip.Wire.Defs
import Silmaril.Formats.Compression.Zlib.Native.Defs
import Silmaril.Formats.Tar.Wire.Defs
import Silmaril.Formats.Zip.Defs

open Silmaril SqliteABI CReflect
open Formats.Sqlite.File.Header (Raw)
open ScalarABI (Target)
namespace ReflectFormats

theorem headers (f : Raw.Field) :
    Raw.Field.slots.fromFin (Raw.Field.slots.toFin f) = f ∧
    Raw.Field.slots.type .pageSize = Vector UInt8 2 ∧
    PointerFree Raw ∧ PointerFree Elf.CAbi.Header.Elf64_Ehdr :=
  ⟨Raw.Field.slots.from_to f, rfl, pointerFree _, pointerFree _⟩

theorem handle :
    PointerDecl.target? (Stable.Pointer .stmt) = some (Stable.Opaque .stmt) ∧
    PointerDecl.nullable? (Stable.Pointer .stmt) = none ∧
    pointerInfo (Stable.Opaque .stmt) = .unknown := by
  fail_if_success have := (inferInstance : Pointer (Stable.Pointer .stmt))
  fail_if_success have := bindingOf (Stable.Opaque .stmt)
  exact ⟨rfl, rfl, rfl⟩

theorem release :
    (StructLike.fields V35304.VdbeOp).type ⟨6, by decide⟩ = V35304.P4 ∧
    (StructLike.fields V35401.VdbeOp).type ⟨6, by decide⟩ = V35401.P4 ∧
    (shapeOf V35304.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "i64 *") ∧
    (shapeOf V35401.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "FuncDef *") :=
  ⟨rfl, rfl, rfl, rfl⟩

example {A : Type} (abi : A) [ABI.Aligned abi Atom] (t : ExtensionABI.Table) :
    CTypeLikeIn abi (Object t) Atom := inferInstance

theorem sqlitePointers :
    PointerMeta.indirect V35401.VdbeOp (0 : Fin 1) = [⟨6, by decide⟩] ∧
    pointerInfo (Object (Member.flex Handle.value.pointer)) = .indirect :=
  ⟨rfl, rfl⟩

open Formats.Compression in
theorem records :
    (layoutOf Gzip.Wire.FixedHeader).toPair = (10, 1) ∧
    (layoutOf Zlib.Native.gz_header).toPair = (80, 8) ∧
    (layoutOf Formats.Zip.LocalHeader).toPair = (30, 1) ∧
    (layoutOf Formats.Tar.Wire.Block).toPair = (512, 1) :=
  by decide +kernel

end ReflectFormats
