module

import Silmaril.Formats.Sqlite.ABI.Layout.Thms
import Silmaril.Formats.Sqlite.File.Header.Fields.Defs

open Silmaril SqliteABI
namespace ReflectFormats

theorem sqlite :
    Formats.Sqlite.File.Header.Raw.Field.pageSize.layout = (16, 2) ∧
    (layoutOf (Stable.Pointer .stmt)).size = 8 ∧
    (layoutIn ScalarABI.Target.i386SysV (Stable.Pointer .stmt)).size = 4 :=
  ⟨rfl, rfl, rfl⟩

end ReflectFormats
