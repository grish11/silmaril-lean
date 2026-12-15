module

public import Silmaril.Prelude.SQLite.Defs
public import Silmaril.Prelude.Blob.Defs
public import Silmaril.Prelude.Image.Partial.Defs

/-! # SQL observations that retain the tag but erase the BLOB payload -/

@[expose] public section

namespace Silmaril.SQLite

inductive AbstractValue where
  | text (s : String)
  | blob (b : Blob)
  | real (r : Real)
  | integer (i : Int64)

def Value.eraseBlob : Value → AbstractValue
  | .text s => .text s
  | .blob b => .blob (Blob.ofBytes b)
  | .real r => .real r
  | .integer i => .integer i

noncomputable def AbstractValue.restore : AbstractValue → Value
  | .text s => .text s
  | .blob b => .blob b.out
  | .real r => .real r
  | .integer i => .integer i

def AbstractValue.blob? : AbstractValue → Option Blob
  | .blob b => some b
  | _ => none

instance : Image AbstractValue := ⟨fun a v => v.eraseBlob = a⟩
instance : Blob.Image AbstractValue := Silmaril.Image.ofPartial AbstractValue.blob?
instance : PartialCanon Blob AbstractValue := PartialCanon.ofFn AbstractValue.blob?

end Silmaril.SQLite
