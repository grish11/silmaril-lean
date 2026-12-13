module

public import Silmaril.Formats.Bytes
public import Silmaril.Prelude.Blob.Sized.Thms

@[expose] public section
namespace Silmaril.Formats

instance : Blob.Image Bytes := Blob.imageOfBytes Bytes.data
instance : Blob.Bytes Bytes := Blob.Bytes.ofFn Bytes.data
instance : Blob.DynSized Bytes := Blob.DynSized.ofBytes

end Silmaril.Formats
