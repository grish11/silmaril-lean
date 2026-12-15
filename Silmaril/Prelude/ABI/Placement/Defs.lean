module

public import Silmaril.Prelude.ABI.Defs
public import Silmaril.Prelude.OffsetSet.Placement.Defs

/-! # Typed layout plans

Each item retains its original tag beside its placement parameters.
Names can be optional, repeated or absent. No equality test on tags is needed.
-/

@[expose] public section

namespace Silmaril.ABI

open OffsetSet
open OffsetSet.Placement (Field Row)

universe u v w
variable {A : Type u} {τ : Type v} {ι : Type w}

def field (abi : A) [Aligned abi τ] (t : τ) : Field :=
  ⟨size abi t, alignment abi t, alignment_pos abi t⟩

def denseField (abi : A) [HasSize abi τ] (t : τ) : Field := .packed (size abi t)

/-- An ordered specification, before any offsets or padding are computed. -/
structure Plan (α : Type v) where
  items : List (α × Field)

namespace Plan

variable {α : Type v}

def ofFn (f : α → Field) (xs : List α) : Plan α := ⟨xs.map fun x => (x, f x)⟩
def tags (p : Plan α) : List α := p.items.map Prod.fst
def fields (p : Plan α) : List Field := p.items.map Prod.snd
def rows (p : Plan α) : List (α × Row) := Placement.placeLabelled p.items
def spans (p : Plan α) : List Span := Placement.spans p.fields
def extent (p : Plan α) : Nat := Placement.extent p.fields
def alignment (p : Plan α) : Nat := Placement.alignment p.fields
def endOffset (p : Plan α) (tailPad : Bool) : Nat := Placement.endOffset p.fields tailPad
def padding (p : Plan α) (tailPad : Bool) : List Span := Placement.padding p.fields tailPad
def filled (p : Plan α) (tailPad : Bool) : List Span := Placement.filled p.fields tailPad

end Plan

def dense (abi : A) [HasSize abi τ] (xs : List τ) : Plan τ := .ofFn (denseField abi) xs
def natural (abi : A) [Aligned abi τ] (xs : List τ) : Plan τ := .ofFn (field abi) xs

/-- Use `ι := Option Name` when only some fields have names. -/
def denseNamed (abi : A) [HasSize abi τ] (xs : List (ι × τ)) : Plan (ι × τ) :=
  .ofFn (denseField abi ∘ Prod.snd) xs

def naturalNamed (abi : A) [Aligned abi τ] (xs : List (ι × τ)) : Plan (ι × τ) :=
  .ofFn (field abi ∘ Prod.snd) xs

end Silmaril.ABI
