module

public import Silmaril.Prelude.Blob.Contents.Thms
public import Silmaril.Prelude.Pages.Read.Thms

/-! # Finite observations of a partial address space -/

@[expose] public section
namespace Silmaril.Blob

/-- A slice in natural byte addresses. The caller supplies both endpoints via a span.
No address arithmetic wraps. Addresses outside the span impose no constraints. -/
structure Window where
  span : Span
  lookup : Nat → Option UInt8

namespace Window

universe u

/-- A total indexed source, without constructing the full list. -/
def ofFn {n : Nat} (f : Fin n → UInt8) : Window :=
  ⟨⟨0, n⟩, fun i => if h : i < n then some (f ⟨i, h⟩) else none⟩

/-- Explicit slice of an unbounded partial reader. Use `whole` for finite sources. -/
def ofSource {S : Type u} [PageRead.ByteSource S] (src : S) (span : Span) : Window :=
  ⟨span, PageRead.ByteSource.byte? src⟩

/-- Use the declared extent, including any trailing gaps. -/
def whole {S : Type u} [PageRead.ByteSource S] [PageRead.Extent S] (src : S) : Window :=
  ofSource src ⟨0, PageRead.Extent.length src⟩

def Compatible (w : Window) (xs : List UInt8) : Prop :=
  xs.length = w.span.length ∧ ∀ i < w.span.length, ∀ b,
    w.lookup (w.span.start + i) = some b → xs[i]? = some b

instance : Image Window := ⟨fun w b => w.Compatible b.out.data.toList⟩

def Covered (w : Window) : Prop :=
  ∀ i < w.span.length, (w.lookup (w.span.start + i)).isSome

/-- Read only the requested relative span. Any hole or overrun fails. -/
def read? (w : Window) (s : Span) : Option (List UInt8) :=
  if s.Fits w.span.length then PageRead.readExact? w.lookup (w.span.start + s.start) s.length
  else none

end Window
end Silmaril.Blob
