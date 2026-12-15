module

public import Silmaril.Prelude.LayoutRep.Thms
public import Silmaril.Prelude.StructLayout.Defs
public import Silmaril.Prelude.ByteStruct.Codec.Defs

/-! # Bridge to erased Blob images

These constructors are explicit so that choosing a layout does not replace
a carrier's existing Blob interpretation.
-/

@[expose] public section
namespace Silmaril

namespace LayoutRep

universe u
variable {T : Type u} {g : T → Layout} (M : Model T g)

def Model.images (x : T) : Blobs := ⟨⟨M.valid x⟩, M.nonempty x⟩

@[instance_reducible] def Model.image : Blob.Image T := ⟨fun x b => M.valid x b.out⟩

theorem Model.image_iff (x : T) (b : ByteArray) :
    M.image.IsImage x (Blob.ofBytes b) ↔ M.valid x b := by
  change M.valid x (Blob.ofBytes b).out ↔ _
  rw [Blob.out_ofBytes]

@[instance_reducible] def Model.dynSized : @Blob.DynSized T M.image :=
  letI := M.image
  ⟨fun x => (g x).size, fun x => ⟨(M.nonempty x).elim fun b h => ⟨_, (M.image_iff x b).mpr h⟩⟩,
    fun h => M.size_eq h⟩

@[instance_reducible] def Model.sized {l : Layout} (M : Fixed T l) : @Blob.Sized T M.image :=
  letI := M.image
  ⟨l.size, M.dynSized.inhabitedImage, fun h => M.size_eq h⟩

@[instance_reducible] def Selector.representative {S : Type} {h : S → Layout}
    {model : Model S h} (s : Selector model) : @StructLayout.Representative S model.image :=
  letI := model.image
  ⟨s.encode, fun x => (model.image_iff _ _).mpr (s.mem x)⟩

end LayoutRep

-- A fresh wrapper has its own interpretation. Its selected geometry
-- stays fixed when it becomes a field of a record under another profile.
universe v w
variable {A : Type v} {P : Type w} {abi : A} {T : Type}

namespace PlatformLayout

variable [HasLayoutIn abi T] [HasLayoutRepIn abi T]

instance : Blob.Image (PlatformLayout abi T) := (layoutRep (PlatformLayout abi T)).image
instance : Blob.Sized (PlatformLayout abi T) := (layoutRep (PlatformLayout abi T)).sized
instance [s : LayoutRep.Selector (layoutRep (PlatformLayout abi T))] :
    StructLayout.Representative (PlatformLayout abi T) := s.representative
instance (profile : P) : ByteStruct.Alignment profile (PlatformLayout abi T) :=
  ⟨(layoutIn abi T).align, (layoutIn abi T).positive⟩

end PlatformLayout

namespace Packed

variable [HasPackedLayout T]

instance : Blob.Image (Packed T) := (layoutRep (Packed T)).image
instance : Blob.Sized (Packed T) := (layoutRep (Packed T)).sized
instance [s : LayoutRep.Selector (layoutRep (Packed T))] :
    StructLayout.Representative (Packed T) := s.representative
instance (profile : P) : ByteStruct.Alignment profile (Packed T) :=
  ⟨(layoutOf (Packed T)).align, (layoutOf (Packed T)).positive⟩

end Packed

instance : LayoutLike ByteArray := ⟨fun b => .packed b.size⟩
instance : HasDynamicLayoutRep ByteArray := ⟨.ofBytes _ id (fun _ => rfl)⟩
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := ByteArray)) :=
  ⟨id, fun _ => rfl⟩

variable {n : Nat}

instance : HasLayout (Blob.FixedBytes n) := ⟨.packed n⟩
instance : HasLayoutRep (Blob.FixedBytes n) := ⟨.ofBytes _ Blob.bytes (fun x => x.size_eq)⟩
instance : HasPackedLayout (Blob.FixedBytes n) :=
  .ofDefault (LayoutRep.Model.ofBytes_noPadding _ _ (fun x => x.size_eq))
instance : IsPacked (Blob.FixedBytes n) := ⟨rfl, fun _ _ => Iff.rfl⟩
instance : LayoutRep.Selector (layoutRep (Blob.FixedBytes n)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : LayoutRep.Selector (HasPackedLayout.model (T := Blob.FixedBytes n)) :=
  ⟨Blob.bytes, fun _ => rfl⟩

end Silmaril
