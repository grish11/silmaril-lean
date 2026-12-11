module

public import Silmaril.Apps.Sqlar.Parents

/-! Directory finalization after all files have been installed. The host
supplies the first failing key and its progress. There is no new wire reply. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.DirLoop
open Formats.Sqlite.Sqlar OneDir

def written (old : Cache) (fs : Vfs) (l : Phases) : Vfs :=
  l.files.foldl (file old .installed) (l.mkdir.foldl mkdir fs)

/-- Visit the supplied list in order. A stop at .installed represents an
error after timestamp readback, for example while closing the descriptor. -/
def loop (old : Cache) (stop : Option (String × Finalize)) : List String → Vfs → Vfs
  | [], fs => fs
  | k :: ks, fs =>
    match stop with
    | some (name, s) =>
      if k = name then metadata old s fs k
      else loop old stop ks (metadata old .installed fs k)
    | none => loop old none ks (metadata old .installed fs k)

def run (old : Cache) (fs : Vfs) (reserved keys : List String)
    (stop : Option (String × Finalize)) : Vfs :=
  let l := phases old keys
  if FlatFiles.free fs reserved l.top then loop old stop l.finalize (written old fs l) else fs

/-- Unconfirmed timestamps are omitted, including a clamped host value. -/
def visible (d : Member) : Finalize → Node
  | .chmodError => privateDir
  | .timeError => ⟨.directory, some (d.row.mode % 512), none⟩
  | .installed => d.node

end Silmaril.Apps.Sqlar.DirLoop
