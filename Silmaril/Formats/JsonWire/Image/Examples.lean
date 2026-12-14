module

import Silmaril.Formats.JsonWire.Defs
import Silmaril.Prelude.Blob.Thms
import Silmaril.Prelude.Image.Category.Thms

/-! # An RFC 8259 syntax tree and all its wire spellings -/

namespace Silmaril.Formats.JsonWire.ImageExamples

open CategoryTheory

structure Tagged where
  label : String
  tree : Ast Decimal

local instance : Image (Ast Decimal) Tagged := Image.ofFn Tagged.tree
local instance : Canon (Ast Decimal) Tagged := Canon.ofFn Tagged.tree

-- Neither the tree nor the tagged carrier needs a byte interpretation.
def tagged : Image.SpecificObj (Ast Decimal) :=
  Image.SpecificObj.of _ Tagged _ fun _ => trivial

def forgetLabel : tagged ⟶ Image.SpecificObj.raw (Ast Decimal) :=
  Image.SpecificObj.toRaw _ tagged

example (h : Tagged) : forgetLabel.hom.fn h = h.tree := rfl

-- Interpret an AST by the inverse relation of the ordinary RFC reader.
-- This includes every accepted spelling, independently of the printer.
local instance : Blob.Image (Ast Decimal) :=
  ⟨fun tree b => ∃ text : Bytes, parse? text = some tree ∧ b = Blob.ofBytes text.data⟩

local instance : Blob.Image Tagged := Image.comp Blob (Ast Decimal) Tagged
local instance : Image.Composes Blob (Ast Decimal) Tagged := ⟨fun _ _ => Iff.rfl⟩

def compact : Bytes := ⟨"null".toUTF8⟩
def padded : Bytes := ⟨" null ".toUTF8⟩
def value : Tagged := ⟨"sample", .scalar none⟩

theorem compact_parses : parse? compact = some value.tree := by rfl
theorem padded_parses : parse? padded = some value.tree := by rfl

theorem distinct_spellings : Blob.ofBytes compact.data ≠ Blob.ofBytes padded.data :=
  fun eq => (by decide : compact.data ≠ padded.data)
    ((Blob.valEq_iff_bytes_eq compact.data padded.data).1 (valEq_iff_canon_eq.2 eq))

theorem spelling (s : Bytes) (hs : parse? s = some value.tree) :
    Blob.IsImage value (Blob.ofBytes s.data) :=
  ⟨value.tree, rfl, s, hs, rfl⟩

theorem singleton_tree_many_spellings : IsCanon (Ast Decimal) value ∧ ¬ Blob.IsAtom value :=
  ⟨inferInstance, fun h =>
    distinct_spellings (h.unique (spelling compact compact_parses) (spelling padded padded_parses))⟩

/-- The categorical interpretation recovers precisely the same set of spellings. -/
def spellings : Image.SpecificObj (Ast Decimal) ⥤ Image.ImagesObj Blob .exact :=
  Image.SpecificObj.toImages .exact ⋙ Image.ImagesObj.postcompose Blob .exact

example (h : Tagged) (b : Blob) : (spellings.obj tagged).obj.mem h b ↔ Blob.IsImage h b := Iff.rfl

example (h : Tagged) (b : Blob) : Blob.IsImage h b ↔ Blob.IsImage h.tree b :=
  Image.Composes.ofCanonImage (Canon.image (V := Ast Decimal) h) b

end Silmaril.Formats.JsonWire.ImageExamples
