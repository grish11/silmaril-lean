module

public import Silmaril.Machine.HDD.Blob.Thms

/-! # Concatenation of logical disk files

Files may differ in page size. Joining descriptors retains the original trees and
each logical EOF, even in the middle of a physical page.
-/

@[expose] public section
namespace Silmaril.Machine.HDD

/-- Opt into observing the full physical extent, including padding. -/
def Tree.asFile {p h : Nat} (t : Tree p h) : File p :=
  ⟨h, capacity p h, t, Nat.le_refl _⟩

structure FileSeq where
  files : List (Sigma File)

def File.seq {p : Nat} (f : File p) : FileSeq := ⟨[⟨p, f⟩]⟩

namespace FileSeq

def empty : FileSeq := ⟨[]⟩
def append (a b : FileSeq) : FileSeq := ⟨a.files ++ b.files⟩

instance : EmptyCollection FileSeq := ⟨empty⟩
instance : Append FileSeq := ⟨append⟩
instance : Mul FileSeq := ⟨append⟩
instance : One FileSeq := ⟨empty⟩

/-- Scan file descriptors only. -/
def byteLength (s : FileSeq) : Nat := (s.files.map fun f => f.2.byteLength).sum

/-- Dense specification, including in-file zeros. -/
def toList (s : FileSeq) : List UInt8 := s.files.flatMap fun f => f.2.toList

/-- Skip files before the range, stop after its last byte, and visit only
the intersecting portions of each sparse tree. -/
def readFiles : List (Sigma File) → Nat → Nat → KBytes
  | [], _, _ => .empty
  | f :: fs, off, count =>
    let n := f.2.byteLength
    if n ≤ off then readFiles fs (off - n) count
    else if count ≤ n - off then f.2.readRange off count
    else f.2.readRange off count ++ readFiles fs 0 (count - (n - off))

def segment? (s : FileSeq) (span : Span) : Option KBytes :=
  if span.Fits s.byteLength then some (readFiles s.files span.start span.length) else none

/-- Only explicit byte export expands the logical contents. -/
def toByteArray (s : FileSeq) : ByteArray := (readFiles s.files 0 s.byteLength).toByteArray

instance : Blob.Image FileSeq := Blob.imageOfBytes toByteArray
instance : Blob.Bytes FileSeq := Blob.Bytes.ofFn toByteArray

end FileSeq
end Silmaril.Machine.HDD
