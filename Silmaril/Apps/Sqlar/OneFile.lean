module

public import Silmaril.Apps.Sqlar.Frames

/-! Visible effects of installing one flat regular file. This is a host
contract over the existing write key. Admission is unchanged. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.OneFile
open Formats.Sqlite.Sqlar

def Flat (k : String) : Prop := k.splitOn "/" = [k]
  deriving Decidable

/-- Progress at the filesystem boundary. Installation can precede a failed
close, interpreter exit or stdout write. -/
inductive Progress where
  | beforeCreate
  | writeError (visible : Nat)
  | chmodError
  | timeError
  | installed

/-- All effects refer to the same key and newly created descriptor.
A timestamp is recorded only after successful readback. -/
inductive Effect where
  | createExclusive
  | write (bytes : ByteArray)
  | chmod (bits : Nat)
  | mtime (seconds : Int)

def steps (b : ByteArray) (mode : Nat) (t : Int) : Progress → List Effect
  | .beforeCreate => []
  | .writeError n => [.createExclusive, .write (b.extract 0 n)]
  | .chmodError => [.createExclusive, .write b]
  | .timeError => [.createExclusive, .write b, .chmod (mode &&& 511)]
  | .installed => [.createExclusive, .write b, .chmod (mode &&& 511), .mtime t]

/-- Resolve a singleton write key in the archive cache. The freshness guard
models the joint preflight and exclusive open under stable resolution. -/
def trace (old : Cache) (fs : Vfs) (reserved : List String) (k : String)
    (stage : Progress) : List Effect :=
  if ¬Flat k ∨ ¬component k ∨ k ∈ reserved ∨ (fs k).isSome then [] else
  match old k with
  | some ⟨mode, t, .file bytes, _⟩ => steps bytes mode t stage
  | _ => []

/-- One aggregate write from offset zero. An absent mtime means unobserved,
including a host timestamp clamped to a value that failed readback. -/
def step : Option Node → Effect → Option Node
  | none, .createExclusive => some ⟨.file .empty, some 384, none⟩
  | some n, .write bytes => some { n with content := .file bytes }
  | some n, .chmod bits => some { n with permissions := some bits }
  | some n, .mtime t => some { n with mtime := some t }
  | prior, _ => prior

def applyAt (fs : Vfs) (k : String) (events : List Effect) : Vfs :=
  fun name => if name = k ∧ (fs k).isNone then events.foldl step (fs k) else fs name

end Silmaril.Apps.Sqlar.OneFile
