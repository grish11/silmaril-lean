module

public import Silmaril.Prelude.Blob.Carriers.Thms
public import Silmaril.Prelude.Blob.Concat.Thms

/-! Byte concatenation preserves the existing count caches. Indexed carriers
use a sum of widths, leaving arithmetic on bit vectors alone. -/

@[expose] public section
namespace Silmaril

instance : EmptyCollection KLBytes := ⟨KLBytes.empty⟩
instance : One KLBytes := ⟨KLBytes.empty⟩
instance : Mul KLBytes := ⟨KLBytes.append⟩
instance : Blob.PreservesAppend KLBytes := ⟨fun x y => KBytes.toBlob_append x.toBytes y.toBytes⟩
instance : Blob.PreservesMul KLBytes := ⟨fun x y => Blob.map_append x y⟩
instance : Blob.PreservesEmpty KLBytes := ⟨rfl⟩
instance : Blob.PreservesOne KLBytes := ⟨rfl⟩

instance : EmptyCollection KWBytes := ⟨KWBytes.empty⟩
instance : One KWBytes := ⟨KWBytes.empty⟩
instance : Mul KWBytes := ⟨KWBytes.append⟩
instance : Blob.PreservesAppend KWBytes := ⟨fun x y => KBytes.toBlob_append x.toBytes y.toBytes⟩
instance : Blob.PreservesMul KWBytes := ⟨fun x y => Blob.map_append x y⟩
instance : Blob.PreservesEmpty KWBytes := ⟨rfl⟩
instance : Blob.PreservesOne KWBytes := ⟨rfl⟩

universe u
variable {n m : Nat}

def KBytesN.append (a : KBytesN n) (b : KBytesN m) : KBytesN (n + m) where
  bytes := a.bytes ++ b.bytes
  wf := KBytes.wf_append a.wf b.wf
  len := by change a.bytes.len + b.bytes.len = _; rw [a.len, b.len]

instance : HAppend (KBytesN n) (KBytesN m) (KBytesN (n + m)) := ⟨KBytesN.append⟩

theorem KBytesN.coe_append (a : KBytesN n) (b : KBytesN m) :
    ((a ++ b : KBytesN (n + m)) : Blob) = (a : Blob) ++ (b : Blob) :=
  KBytes.toBlob_append a.bytes b.bytes

theorem TBytes.coe_append {α : Type u} (tag : α) (a : TBytes α n) (b : TBytes α m) :
    (TBytes.append tag a b : Blob) = (a : Blob) ++ (b : Blob) :=
  Blob.ofBytes_buffer_append a.bytes b.bytes

theorem ByteVec.coe_join (low : ByteVec n) (high : ByteVec m) :
    (ByteVec.join low high : Blob) = (low : Blob) ++ (high : Blob) := by
  change Blob.ofBytes (Blob.buffer (ByteVec.join low high).toListLE) = _
  rw [ByteVec.join_toListLE, Blob.ofBytes_buffer_append]
  rfl

end Silmaril
