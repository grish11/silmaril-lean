module

public import Silmaril.Machine.Page.PageLike
public import Silmaril.Prelude.Blob.Window.Thms

/-! # Compressed pages in increasing byte-address order -/

@[expose] public section
namespace Silmaril.Machine.Page

variable {h : Nat}

instance : Blob.Image (Page h) := Blob.imageOfBytes (Blob.buffer ∘ PageLike.toList)
instance : Blob.Bytes (Page h) := Blob.Bytes.ofFn (Blob.buffer ∘ PageLike.toList)
instance : Blob.Sized (Page h) := Blob.Sized.ofBytes (2 ^ h) PageLike.length_toList

def blobWindow (p : Page h) : Blob.Window := Blob.Window.ofFn p.readFin

theorem blobWindow_image (p : Page h) :
    Blob.CanonImage (blobWindow p) (Blob.toBlob p) := Blob.Window.ofFn_image p.readFin

end Silmaril.Machine.Page
