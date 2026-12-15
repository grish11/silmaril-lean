module

public import Silmaril.Prelude.ByteStruct.Defs
public import Silmaril.Prelude.Niche.Defs

/-! # Width certificates for polymorphic C fields -/

public section
namespace Silmaril

variable {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]

/-- The scalar uses the UInt32 leaf and its four-byte image. -/
instance [h : ByteStruct.CWidth abi UInt32] : ByteStruct.CWidth abi Char :=
  ⟨h.width_eq⟩

/-- A restriction retains both the parent's C type and its byte width. -/
instance {T : Type} {p : T → Prop} [CLayout.HasType T] [Blob.Image T] [Blob.Bytes T]
    [Blob.Sized T] [h : ByteStruct.CWidth abi T] : ByteStruct.CWidth abi (Restricted T p) :=
  ⟨h.width_eq⟩

end Silmaril
