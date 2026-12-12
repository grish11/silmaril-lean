module

public import Silmaril.Apps.Sqlar.Receipt

/-! Pure composition of the calls in archiveSnapshot and execute.
The two envelope/body pairs have already crossed the pipe. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.Handoff
open Formats.Sqlite.Sqlar

structure Prepared where
  frames : List Frames.Frame
  archive : Archive
  plan : Plan

/-- Model successful preparation, forgetting only error messages.
No sorting or filtering of the initial dictionary takes place. -/
def prepare? (c : Call) (ah ab sh sb : ByteArray) : Option Prepared := do
  let fs ← Frames.decode? ah ab
  let a ← (fs.mapM Frames.Frame.archived).toOption
  let disk ← Frames.sources? c.input sh sb
  let p ← (plan c.q a disk).toOption
  return ⟨fs, a, p⟩

/-- The archive retains both the decoded content and the original
stored value. Only files have a packed payload on the snapshot pipe. -/
def source (m : Member) : Source :=
  let packed := match m.row.data with
    | .blob b => b
    | _ => ByteArray.empty
  ⟨m.row.mode, m.row.mtime, m.content, packed⟩

def cache (a : Archive) : Cache :=
  fun k => (a.find? (fun m => m.name == k)).map source

end Silmaril.Apps.Sqlar.Handoff
