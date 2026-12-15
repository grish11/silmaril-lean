module

public import Silmaril.Prelude.Blob.Packed.Thms
public import Silmaril.Prelude.Bytes.Like
public import Silmaril.Prelude.Bytes.Literal.Window.Thms
public import Silmaril.Prelude.Bytes.Tagged.Thms
public import Silmaril.Prelude.KWBytes.Thms
public import Silmaril.Prelude.CacheLine.Defs
public import Silmaril.Prelude.Sector.Defs
public import Silmaril.Prelude.Page.Family.Thms
public import Silmaril.Prelude.Page.ListAdapter
public import Silmaril.Prelude.Pages.Thms
public import Silmaril.Prelude.Paged.Thms
public import Silmaril.Prelude.NBytes.Thms

/-! # Finite byte carriers

These instances describe contents. Counts, tags, block boundaries and unused padding
do not contribute bytes. Lengths use indices or cached metadata where certified.
-/

@[expose] public section
namespace Silmaril.Blob

universe u
variable {n c : Nat} {α : Type u}

instance : Image {t : KBytes // t.wf = true} :=
  imageOfBytes fun (x : {t : KBytes // t.wf = true}) => x.val.toByteArray
instance : Bytes {t : KBytes // t.wf = true} :=
  Bytes.ofFn fun (x : {t : KBytes // t.wf = true}) => x.val.toByteArray
instance : DynSized {t : KBytes // t.wf = true} :=
  DynSized.withLength (fun x => x.val.len) fun x => x.val.length_toList x.property

instance : Image KBytes.Literal := imageOfBytes (KBytes.toByteArray ∘ KBytes.Literal.bytes)
instance : Bytes KBytes.Literal := Bytes.ofFn (KBytes.toByteArray ∘ KBytes.Literal.bytes)
instance : DynSized KBytes.Literal :=
  DynSized.withLength KBytes.Literal.logicalLen fun x => x.bytes.length_toList x.wf

instance : Image KLBytes := imageOfBytes (KBytes.toByteArray ∘ KLBytes.toBytes)
instance : Bytes KLBytes := Bytes.ofFn (KBytes.toByteArray ∘ KLBytes.toBytes)
instance : DynSized KLBytes :=
  DynSized.withLength KLBytes.byteCount fun x => x.toBytes.length_toList x.bytes_wf

instance : Image KWBytes := imageOfBytes (KBytes.toByteArray ∘ KWBytes.toBytes)
instance : Bytes KWBytes := Bytes.ofFn (KBytes.toByteArray ∘ KWBytes.toBytes)
instance : DynSized KWBytes :=
  DynSized.withLength KWBytes.byteCount fun x => x.toBytes.length_toList x.toText.bytes_wf

/-- N-ary leaves contain base-256 digits. Internal caches do not contribute bytes. -/
def nContents (t : NBytes) : ByteArray := buffer (t.toList.map UInt8.ofNat)

instance : Image NBytes := imageOfBytes nContents
instance : Bytes NBytes := Bytes.ofFn nContents

def framedContents (t : FramedKBytes n) : ByteArray :=
  buffer ((t.pages.toList.map PageLike.toList).flatten.take t.logicalLen)

instance : Image (FramedKBytes n) := imageOfBytes framedContents
instance : Bytes (FramedKBytes n) := Bytes.ofFn framedContents

instance : Image (KBytesN n) := imageOfBytes (buffer ∘ KBytesN.toList)
instance : Bytes (KBytesN n) := Bytes.ofFn (buffer ∘ KBytesN.toList)
instance : Sized (KBytesN n) := Sized.ofBytes n KBytesN.length_toList

instance : Image (TBytes α n) := imageOfBytes (buffer ∘ TBytes.bytes)
instance : Bytes (TBytes α n) := Bytes.ofFn (buffer ∘ TBytes.bytes)
instance : Sized (TBytes α n) := Sized.ofBytes n TBytes.length_bytes

instance : Image (KBytesPage n) := imageOfBytes (KBytes.toByteArray ∘ KBytesPage.bytes)
instance : Bytes (KBytesPage n) := Bytes.ofFn (KBytes.toByteArray ∘ KBytesPage.bytes)
instance : Sized (KBytesPage n) :=
  Sized.ofBytes n fun x => (x.bytes.length_toList x.bytes_wf).trans x.bytes_len

instance : Image Sector := imageOfBytes (buffer ∘ Sector.toListLE)
instance : Bytes Sector := Bytes.ofFn (buffer ∘ Sector.toListLE)
instance : Sized Sector := Sized.ofBytes 512 fun _ => KBytes.length_unpack _ _

instance : Image CacheLine := imageOfBytes (buffer ∘ CacheLine.toListLE)
instance : Bytes CacheLine := Bytes.ofFn (buffer ∘ CacheLine.toListLE)
instance : Sized CacheLine := Sized.ofBytes 64 fun _ => KBytes.length_unpack _ _

instance : Image (SizedList n) := imageOfBytes (buffer ∘ Subtype.val)
instance : Bytes (SizedList n) := Bytes.ofFn (buffer ∘ Subtype.val)
instance : Sized (SizedList n) := Sized.ofBytes n fun x => x.property

instance : Image (Fin n → UInt8) := imageOfBytes (buffer ∘ List.ofFn)
instance : Bytes (Fin n → UInt8) := Bytes.ofFn (buffer ∘ List.ofFn)
instance : Sized (Fin n → UInt8) := Sized.ofBytes n fun _ => List.length_ofFn

section
variable {w : Nat} [ByteView α w]

instance : Image (PagedBytes α) := imageOfBytes (buffer ∘ PagedBytes.toBytes)
instance : Bytes (PagedBytes α) := Bytes.ofFn (buffer ∘ PagedBytes.toBytes)
instance : DynSized (PagedBytes α) := DynSized.withLength PagedBytes.size PagedBytes.length_toBytes

end

variable {P : Nat → Type u} [PageFamily P]

instance : Image (FamilyTree P n) := imageOfBytes (buffer ∘ FamilyTree.toBytes)
instance : Bytes (FamilyTree P n) := Bytes.ofFn (buffer ∘ FamilyTree.toBytes)
instance : Sized (FamilyTree P n) := Sized.ofBytes (2 ^ n) FamilyTree.length_toBytes

instance : Image (PageSeq P n c) := imageOfBytes (buffer ∘ PageSeq.toBytes)
instance : Bytes (PageSeq P n c) := Bytes.ofFn (buffer ∘ PageSeq.toBytes)
instance : Sized (PageSeq P n c) := Sized.ofBytes (c * 2 ^ n) PageSeq.length_toBytes

end Silmaril.Blob

namespace Silmaril.BytesLike

universe u
variable (S : Type u) [BytesLike S]

/-- Opt in to precisely the existing spelling relation, including empty or multiple images.
This is explicit so it never competes with a carrier's contents interpretation. -/
@[instance_reducible] def blobImage : Blob.Image S :=
  ⟨fun s b => ∃ xs, denote s xs ∧ b = Blob.ofBytes (Blob.buffer xs)⟩

@[instance_reducible] def blobBytes [Functional S] [BytesToList S] : @Blob.Bytes S (blobImage S) :=
  letI := blobImage S
  ⟨Blob.buffer ∘ toByteList, fun s =>
    ⟨⟨_, BytesToList.sound s, rfl⟩, fun ⟨xs, h, eq⟩ =>
      eq.trans (congrArg (Blob.ofBytes ∘ Blob.buffer) (functional s xs _ h (BytesToList.sound s)))⟩⟩

end Silmaril.BytesLike
