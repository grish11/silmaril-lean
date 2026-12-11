module

public import Silmaril.Apps.Sqlar.DirLoop

/-! One selected symbolic link, regular files and implicit parents. The
host supplies progress after the regular file phase. No new admission. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.OneLink
open Formats.Sqlite.Sqlar OneDir

def Profile (ms : Archive) (m : Member) (t : String) : Prop :=
  m ∈ ms ∧ m.content = .link t ∧
    ∀ n ∈ ms, Parents.Spelling n.name ∧ (n = m ∨ ∃ b, n.content = .file b)

structure Ready (old : Cache) (ms : Archive) (m : Member) (t : String) (l : Phases) : Prop where
  profile : Profile ms m t
  cached : ∀ n ∈ ms, ∃ packed, old n.name = some ⟨n.row.mode, n.row.mtime, n.content, packed⟩
  target : relative t ∧ ∃ n ∈ ms, n.isFile ∧ n.name = targetName m.name t ∧ n.name ≠ m.name
  top : ∀ k, k ∈ l.top ↔ footprint ms k ∧ '/' ∉ k.toList
  mkdir : ∀ k, k ∈ l.mkdir ↔ footprint ms k ∧ k ∉ ms.map Member.name
  order : l.files = (ms.filter Member.isFile).map Member.name ++ [m.name]
  once : l.mkdir.Nodup ∧ l.files.Nodup
  finalize : l.finalize = []

inductive Progress where
  | createError
  | timeError
  | installed

/-- Create at the link key only. No chmod, and no timestamp is confirmed
until the non-following utime and stat have both succeeded. -/
def place (old : Cache) (fs : Vfs) (k : String) (s : Progress) : Vfs :=
  match old k with
  | some ⟨_, stamp, .link t, _⟩ => fun x =>
    if x = k ∧ (fs k).isNone then
      let created := some ⟨.link t, none, none⟩
      match s with
      | .createError => none
      | .timeError => created
      | .installed => OneFile.step created (.mtime stamp)
    else fs x
  | _ => fs

/-- In this profile the last non-directory iteration is the sole link. -/
def prior (old : Cache) (fs : Vfs) (l : Phases) : Vfs :=
  DirLoop.written old fs {l with files := l.files.dropLast}

def run (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Progress) : Vfs :=
  let l := phases old keys
  if FlatFiles.free fs reserved l.top then
    match l.files.getLast? with
    | some k => place old (prior old fs l) k s
    | none => fs
  else fs

end Silmaril.Apps.Sqlar.OneLink
