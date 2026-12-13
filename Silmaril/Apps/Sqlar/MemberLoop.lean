module

public import Silmaril.Apps.Sqlar.MkdirLoop

/-! The non-link iterations after directory creation. Selected directory
rows still visit their parent descriptor. Implicit parents have no row. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.MemberLoop
open Formats.Sqlite.Sqlar

def order (old : Cache) (keys : List String) : List String :=
  keys.filter fun k => !FlatFiles.linkKey old k

/-- A first error, classified by the host. Only parent open/close apply
to directory rows. Close here follows all earlier steps succeeding. -/
inductive Fault where
  | parentOpen
  | create
  | fdopen
  | write (visible : Nat)
  | flush (visible : Nat)
  | chmod
  | utime
  | readback
  | fileClose
  | parentClose

def Fault.progress : Fault → OneFile.Progress
  | .parentOpen | .create => .beforeCreate
  | .fdopen => .writeError 0
  | .write n | .flush n => .writeError n
  | .chmod => .chmodError
  | .utime | .readback => .timeError
  | .fileClose | .parentClose => .installed

/-- Reuse ordered visits and the key-local file effects. A cached
directory has no file effects, even on a failing descriptor visit. -/
def run (old : Cache) (keys : List String) (stop : Option (String × Fault))
    (made : Vfs) : Except Vfs Vfs :=
  let log := FlatFiles.visits (order old keys) (stop.map fun (k, e) => (k, e.progress))
  let w := log.foldl (fun fs (k, s) => OneDir.file old s fs k) made
  if stop.isSome then .error w else .ok w

end Silmaril.Apps.Sqlar.MemberLoop
