module

public import Silmaril.Apps.Sqlar.LinkLoop

/-! Creation of the directory set before any member iteration. As in
the later phases, the host supplies the first stopping key and progress. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.MkdirLoop
open Formats.Sqlite.Sqlar OneDir

inductive Progress where
  | beforeCreate
  | created

def step (fs : Vfs) (visit : String × Progress) : Vfs :=
  match visit with
  | (_, .beforeCreate) => fs
  | (k, .created) => mkdir fs k

/-- Both branches retain the filesystem. Only success enters the member
loop. A stop at .created denotes a parent-close error after mkdir. -/
def run (old : Cache) (fs : Vfs) (reserved keys : List String)
    (stop : Option (String × Progress)) : Except Vfs Vfs :=
  let l := phases old keys
  if FlatFiles.free fs reserved l.top then
    let visits := FlatFiles.visitsUntil .created l.mkdir stop
    let made := visits.foldl step fs
    if stop.isSome then .error made else .ok made
  else .error fs

end Silmaril.Apps.Sqlar.MkdirLoop
