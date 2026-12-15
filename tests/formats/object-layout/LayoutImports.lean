module

import LayoutFixture
import Silmaril.Formats.Sqlite.ABI.Layout.Thms
import Silmaril.Formats.Sqlite.ABI.Layout.Normal
import Silmaril.Formats.Sqlite.ExtensionABI.Thms
import Silmaril.Formats.Sqlite.ExtensionABI.Normal
import Silmaril.Prelude.LayoutTree.Normal.Family
import Silmaril.Prelude.LibC.Thms
import Silmaril.Prelude.RustLayout.Thms
import Silmaril.Prelude.Niche.Representation
import Silmaril.Prelude.Unicode.Thms

/-! Check inference with all these providers in scope. -/

open Silmaril SqliteABI LayoutFixture
namespace LayoutImports

theorem incomplete :
    partialLayoutOf (Stable.Opaque .apiRoutines) = .error .opaque ∧
    LookupLayoutTreeIn.tree? ScalarABI.Target.i386SysV LibC.FILE = none := by
  fail_if_success have := layoutOf (Stable.Opaque .apiRoutines)
  fail_if_success have := dnfOf (Stable.Opaque .apiRoutines)
  fail_if_success have := treeOf LibC.FILE
  exact ⟨rfl, rfl⟩

theorem table {A : Type} (abi : A) [ABI.Aligned abi Atom] :
    partialLayoutIn abi ExtensionABI.V35401.sqlite3_api_routines =
      .ok (treeIn abi ExtensionABI.V35401.sqlite3_api_routines).layout := rfl

theorem products {A : Type} (abi : A) [ABI.Aligned abi Atom]
    (s : PublicStruct) (t : ExtensionABI.Table) :
    (conjOf (Stable.Struct s)).general = (treeOf (Stable.Struct s)).general ∧
    (conjIn abi (Object t)).general = (treeIn abi (Object t)).general :=
  ⟨conjOf_general _, conjIn_general _ _⟩

theorem p4 :
    ((treeOf V35304.VdbeOp).leafAt? [6, 3]).map (fun x => (x.id, x.offset)) =
      some (.ptr "i64 *", 16) ∧
    ((treeOf V35401.VdbeOp).leafAt? [6, 3]).map (fun x => (x.id, x.offset)) =
      some (.ptr "FuncDef *", 16) := by decide +kernel

theorem scalar :
    (layoutOf Char).size = 4 ∧
    (LayoutLike.layout (RustLayout.BoundedLike.toLayout ScalarABI.Target.i386SysV
      ScalarABI.RustScalar.char)).size = 4 ∧
    (ABI.field ScalarABI.Target.i386SysV ScalarABI.CScalar.char).size = 1 := ⟨rfl, rfl, rfl⟩

theorem utf8 (cs : List Char) : Blob.bytes (cs.map Blob.UTF8.mk) = (String.ofList cs).toUTF8 :=
  Blob.utf8_bytes_eq cs

theorem nested :
    (conjOf Header).flatten.map (·.offset) = [0, 4, 8] ∧
    (conjIn ScalarABI.Target.x86_64SysV Header).flatten.map (·.offset) = [0, 8, 16] :=
  by decide +kernel

open scoped UnionLike.Singleton in
theorem alternatives (i : (dnfOf Message).alternatives.Index) :
    (UnionLike.arm (dnfOf Message) i).layout = layoutOf Message := by
  fail_if_success have := conjOf Message
  fail_if_success have := conjIn ScalarABI.Target.i386SysV Message
  exact dnfOf_layout Message

theorem instruction {A : Type} (abi : A) [ABI.Aligned abi Atom] :
    ¬ HasConjLayoutTreeIn abi V35401.VdbeOp Atom ∧
    (dnfIn abi V35401.VdbeOp).layout = layoutIn abi V35401.VdbeOp :=
  ⟨fun h => Bool.false_ne_true h.structOnly, dnfIn_layout _ _⟩

theorem reply :
    (treeOf Reply).layout.size = 4 ∧
    (layoutIn ScalarABI.Target.x86_64SysV Reply).size = 8 := by decide +kernel

theorem recover (x : Reply) : Reply.arms.put (Reply.variant x) (Reply.arms.get x) = x :=
  Reply.arms.put_get x

end LayoutImports
