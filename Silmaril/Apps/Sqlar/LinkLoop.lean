module

public import Silmaril.Apps.Sqlar.MixedLink

/-! The stable text-last install loop after the non-link iterations return.
The host supplies the first stop, including a possible error after readback. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.LinkLoop
open Formats.Sqlite.Sqlar OneDir

def regular (old : Cache) (keys : List String) : List String :=
  keys.filter fun k => !isDir old k && !FlatFiles.linkKey old k

def links (old : Cache) (keys : List String) : List String :=
  keys.filter (FlatFiles.linkKey old)

structure Ready (old : Cache) (ms : Archive) (l : Phases) : Prop where
  cached : ∀ n ∈ ms, ∃ packed, old n.name = some ⟨n.row.mode, n.row.mtime, n.content, packed⟩
  target : ∀ m ∈ ms, ∀ t, m.content = .link t →
    relative t ∧ ∃ n ∈ ms, n.isFile ∧ n.name = targetName m.name t ∧ n.name ≠ m.name
  top : ∀ k, k ∈ l.top ↔ footprint ms k ∧ '/' ∉ k.toList
  mkdir : ∀ k, k ∈ l.mkdir ↔ footprint ms k ∧ (k ∉ ms.map Member.name ∨ k ∈ l.finalize)
  files : regular old (ms.map Member.name) = (ms.filter Member.isFile).map Member.name
  order : l.files = regular old (ms.map Member.name) ++ links old (ms.map Member.name)
  once : l.mkdir.Nodup ∧ l.files.Nodup ∧ l.finalize.Nodup
  selected : ∀ n ∈ ms, n.name ∈ l.finalize ↔ n.content = .directory

def prior (old : Cache) (fs : Vfs) (keys : List String) : Vfs :=
  DirLoop.written old fs {phases old keys with files := regular old keys}

/-- An installed node at a stop denotes a parent-close error after readback. -/
def visible (m : Member) (t : String) : OneLink.Progress → Option Node
  | .createError => none
  | .timeError => some ⟨.link t, none, none⟩
  | .installed => some m.node

def loop (old : Cache) (stop : Option (String × OneLink.Progress)) : List String → Vfs → Vfs
  | [], fs => fs
  | k :: ks, fs =>
    match stop with
    | some (name, s) =>
      if k = name then OneLink.place old fs k s
      else loop old stop ks (OneLink.place old fs k .installed)
    | none => loop old none ks (OneLink.place old fs k .installed)

/-- A stop must name a visited key. Only a returned link loop enters finalization. -/
def run (old : Cache) (fs : Vfs) (reserved keys : List String)
    (stop : Option (String × OneLink.Progress)) (dirs : Option (String × Finalize)) : Vfs :=
  let l := phases old keys
  if FlatFiles.free fs reserved l.top then
    let w := loop old stop (links old keys) (prior old fs keys)
    if stop.isSome then w else DirLoop.loop old dirs l.finalize w
  else fs

end Silmaril.Apps.Sqlar.LinkLoop
