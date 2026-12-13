module

public import Init.Data.ByteArray.Lex
public import Silmaril.Prelude.Blob.Operations.Defs
public import Silmaril.Prelude.Image.Facts.Defs

/-! # Singleton byte observations and checked memory operations -/

@[expose] public section

namespace Silmaril.Blob

universe u v w
variable {S : Type u} {T : Type v} {U : Type w}
variable [Image S] [Image T] [Image U]

abbrev Reads (R : Range) (s : S) (t : T) := Silmaril.Reads R s t
abbrev IsEmpty (s : S) := CanonImage s (zero 0)
abbrev Appends (s : S) (t : T) (r : U) := Silmaril.Image.Appends Blob s t r

/-- Inputs have a common carrier. Convert different carriers with `toBlob`
to combine them in a single list. No framing or decoding is implied. -/
abbrev Catenates [BlobLike S] (xs : List S) (t : T) :=
  CanonImage t (concat (xs.map toBlob))

abbrev IsPrefix (s : S) (t : T) :=
  Silmaril.Image.Satisfies s fun a : Blob => Silmaril.Image.Satisfies t fun b : Blob =>
    ∃ c : Blob, append a c = b

abbrev IsSuffix (s : S) (t : T) :=
  Silmaril.Image.Satisfies s fun a : Blob => Silmaril.Image.Satisfies t fun b : Blob =>
    ∃ c : Blob, append c a = b

/-- Replace exactly `span.length` bytes at `offset` with the source span.
Both spans must fit. Source reads observe the original bytes. -/
def memcpy? (src : ByteArray) (span : Span) (dst : ByteArray) (offset : Nat) : Option ByteArray :=
  if span.Fits src.size ∧ offset + span.length ≤ dst.size then
    some (src.copySlice span.start dst offset span.length)
  else none

/-- First matching index, relative to the start of the supplied byte string. -/
def memchr (a : ByteArray) (needle : UInt8) : Option Nat := a.findIdx? (· == needle)

/-- Lexicographic unsigned-byte order, comparing lengths if one is a prefix. -/
def memcmp (a b : ByteArray) : Ordering := compare a b

/-- Compare exactly `n` bytes from each offset. An invalid span returns `none`. -/
def memcmpAt? (a : ByteArray) (i : Nat) (b : ByteArray) (j n : Nat) : Option Ordering := do
  return memcmp (← segment? ⟨i, n⟩ a) (← segment? ⟨j, n⟩ b)

abbrev Memcpy (s : S) (span : Span) (t : T) (offset : Nat) (r : U) :=
  Silmaril.Image.Satisfies s fun a : Blob => Silmaril.Image.Satisfies t fun b : Blob =>
    Silmaril.Image.Satisfies r fun c : Blob => memcpy? a.out span b.out offset = some c.out

abbrev Memchr (s : S) (needle : UInt8) (result : Option Nat) :=
  Silmaril.Image.Satisfies s fun a : Blob => memchr a.out needle = result

abbrev Memcmp (s : S) (t : T) (result : Ordering) :=
  Silmaril.Image.Satisfies s fun a : Blob => Silmaril.Image.Satisfies t fun b : Blob =>
    memcmp a.out b.out = result

abbrev MemcmpAt (s : S) (i : Nat) (t : T) (j n : Nat) (result : Ordering) :=
  Silmaril.Image.Satisfies s fun a : Blob => Silmaril.Image.Satisfies t fun b : Blob =>
    memcmpAt? a.out i b.out j n = some result

end Silmaril.Blob
