module

public import Silmaril.Prelude.Blob.Carriers.Defs
import Silmaril.Proofs.Prelude.Blob.Carriers.Length

@[expose] public section
namespace Silmaril

universe u
variable {α : Type u} {n : Nat}

instance : Blob.DynSized NBytes := Blob.DynSized.withLength NBytes.byteMeasure fun t => by
  change (t.toList.map UInt8.ofNat).length = _
  rw [List.length_map, Proofs.Blob.Carriers.nLength]

instance : Blob.DynSized (FramedKBytes n) :=
  Blob.DynSized.withLength FramedKBytes.logicalLen (by exact Proofs.Blob.Carriers.framedLength)

theorem KBytes.frame_toBlob (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    Blob.toBlob (b.frame hb n hn) = Blob.toBlob b :=
  congrArg (Blob.ofBytes ∘ Blob.buffer) (FramedKBytes.round_trip b hb n hn)

theorem TBytes.toKBytes_toBlob (t : TBytes α n) : Blob.toBlob t.toKBytes = Blob.toBlob t :=
  congrArg (Blob.ofBytes ∘ Blob.buffer) (TBytes.toList_toKBytes t)

theorem TBytes.blobValEq_iff (a b : TBytes α n) : Blob.ValEq a b ↔ a ≈ b :=
  (Blob.valEq_iff_bytes_eq a b).trans
    ⟨congrArg (fun x : ByteArray => x.data.toList), congrArg Blob.buffer⟩

instance : Image.Agrees Blob (TBytes α n) where
  respects _ _ h := ((TBytes.blobValEq_iff _ _).2 h).2.2
  reflects _ _ h := (TBytes.blobValEq_iff _ _).1 (valEq_iff_imageEq.mpr h)

/-- The older spelling relation additionally checks the caches. -/
theorem KBytes.denote_iff_blob (t : KBytes) (xs : List UInt8) :
    BytesLike.denote t xs ↔ t.wf = true ∧ Blob.ValEq t (Blob.buffer xs) := by
  rw [Blob.valEq_iff_bytes_eq]
  exact and_congr_right fun _ => ⟨congrArg Blob.buffer, congrArg (fun x : ByteArray => x.data.toList)⟩

instance : Blob.AnyBitPattern (KBytesN n) where
  covers b h := by
    let xs := b.out.data.toList
    exact ⟨⟨.leaf xs.length (KBytes.leVal xs), rfl, ((Blob.fixed_support _).mp h).2.symm⟩,
      (Blob.ofBytes_out b).symm.trans (congrArg (Blob.ofBytes ∘ Blob.buffer) (KBytes.unpack_leVal xs).symm)⟩

instance : Blob.Pod (KBytesN n) := Blob.Pod.ofPattern

end Silmaril
