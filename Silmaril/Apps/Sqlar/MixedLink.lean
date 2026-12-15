module

public import Silmaril.Apps.Sqlar.OneLink

/-! Composition of the last link iteration and reverse directory finalization.
The progress observations belong to the host contract. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.MixedLink
open Formats.Sqlite.Sqlar OneDir

def Profile (ms : Archive) (m : Member) (t : String) : Prop :=
  m ∈ ms ∧ m.content = .link t ∧ ∀ n ∈ ms,
    Parents.Spelling n.name ∧ (n = m ∨ n.content = .directory ∨ ∃ b, n.content = .file b)

structure Ready (old : Cache) (ms : Archive) (m : Member) (t : String) (l : Phases) : Prop where
  profile : Profile ms m t
  cached : ∀ n ∈ ms, ∃ packed, old n.name = some ⟨n.row.mode, n.row.mtime, n.content, packed⟩
  target : relative t ∧ ∃ n ∈ ms, n.isFile ∧ n.name = targetName m.name t ∧ n.name ≠ m.name
  top : ∀ k, k ∈ l.top ↔ footprint ms k ∧ '/' ∉ k.toList
  mkdir : ∀ k, k ∈ l.mkdir ↔ footprint ms k ∧ (k ∉ ms.map Member.name ∨ k ∈ l.finalize)
  order : l.files = (ms.filter Member.isFile).map Member.name ++ [m.name]
  once : l.mkdir.Nodup ∧ l.files.Nodup ∧ l.finalize.Nodup
  selected : ∀ n ∈ ms, n.name ∈ l.finalize ↔ n.content = .directory

/-- Functional state with selected directories still awaiting metadata. -/
def pending (fs : Vfs) (ms : Archive) (l : Phases) : Vfs :=
  fun k => if k ∈ l.finalize then some privateDir else install fs ms k

/-- Failed link steps bypass the entire directory loop. -/
def run (old : Cache) (fs : Vfs) (reserved keys : List String) (s : OneLink.Progress)
    (stop : Option (String × Finalize)) : Vfs :=
  let l := phases old keys
  let w := OneLink.run old fs reserved keys s
  match s with
  | .installed => if FlatFiles.free fs reserved l.top then DirLoop.loop old stop l.finalize w else fs
  | _ => w

end Silmaril.Apps.Sqlar.MixedLink
