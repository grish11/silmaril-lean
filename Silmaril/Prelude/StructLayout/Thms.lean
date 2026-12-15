module

public import Silmaril.Prelude.StructLayout.Defs
public import Silmaril.Prelude.ABI.Named.Thms
import Silmaril.Proofs.Prelude.StructLayout.Builder

/-! # Certified layout builders -/

@[expose] public section

namespace Silmaril.StructLayout

variable {S T : Type} {m : Mode}

theorem Field.encode_valid (f : Field S m) (s : S) : f.Valid s (Blob.ofBytes (f.encode s)) :=
  f.repr.mem (f.get s)

theorem Field.size_eq (f : Field S m) {s : S} {a : Blob} (h : f.Valid s a) :
    a.length = f.size (m.input s) :=
  Proofs.Prelude.StructLayout.size_eq f h

theorem Field.placement_abi {A τ : Type} (name : String) (get : S → T) [Blob.Image T]
    [Representative T] [Blob.Sized T] (a : A) (tag : τ) [ABI.Aligned a τ]
    (h : Blob.width T = ABI.size a tag) :
    (Field.abi name get a tag h).placement () = ABI.field a tag :=
  congrArg (fun n => (⟨n, ABI.alignment a tag, ABI.alignment_pos a tag⟩ :
    OffsetSet.Placement.Field)) h

namespace Schema

variable (L : Schema S m)

theorem geometry (x : m.Input S) :
    (L.planAt x).fields = L.fields.map (·.placement x) :=
  Proofs.Prelude.StructLayout.geometry L x

/-- The alignment is independent of the state even when sizes vary. -/
def alignment : Nat :=
  OffsetSet.Placement.alignment (L.fields.map fun f => ⟨0, f.align, f.positive⟩)

theorem alignment_pos : 0 < L.alignment := OffsetSet.Placement.alignment_pos _

theorem alignment_planAt (x : m.Input S) : (L.planAt x).alignment = L.alignment := by
  rw [ABI.Plan.alignment, geometry, alignment]
  induction L.fields with
  | nil => rfl
  | cons f fs ih => exact congrArg (Nat.lcm f.align) ih

theorem packed_padding (x : m.Input S) : (L.packed.planAt x).padding L.packed.tailPad = [] := by
  rw [ABI.Plan.padding, geometry, packed, List.map_map]
  have h := OffsetSet.Placement.padding_packed (L.fields.map (·.size x)) false
  rw [List.map_map] at h; cases m <;> exact h

theorem row_field {x : m.Input S} {i : L.Index} {r : OffsetSet.Placement.Row}
    (h : (i, r) ∈ (L.planAt x).rows) : r.field = (L.field i).placement x :=
  Proofs.Prelude.StructLayout.row_field L h

/-- Independent valid fields and arbitrary exact-length gaps produce a valid image.
Both kinds of slice recover the supplied bytes. -/
theorem assemble_spec (s : S) (data : L.Index → ByteArray) (pad : Span → ByteArray)
    (hd : ∀ i, (L.field i).Valid s (Blob.ofBytes (data i)))
    (hp : ∀ g ∈ (L.planFor s).padding L.tailPad, (pad g).size = g.length) :
    let b := L.assemble s data pad
    L.Valid s (Blob.ofBytes b) ∧
      (∀ i r, (i, r) ∈ (L.planFor s).rows → Blob.segment? r.span b = some (data i)) ∧
      (∀ g ∈ (L.planFor s).padding L.tailPad, Blob.segment? g b = some (pad g)) :=
  Proofs.Prelude.StructLayout.build L s data pad hd hp

theorem encode_spec (s : S) :
    L.Valid s (Blob.ofBytes (L.encode s)) ∧
      (∀ i r, (i, r) ∈ (L.planFor s).rows →
        Blob.segment? r.span (L.encode s) = some ((L.field i).encode s)) ∧
      (∀ g ∈ (L.planFor s).padding L.tailPad,
        Blob.segment? g (L.encode s) = some (Blob.zeros g.length)) :=
  L.assemble_spec s _ _ (fun i => (L.field i).encode_valid s)
    (fun _ _ => (Blob.length_ofBytes _).symm.trans (Blob.length_zero _))

theorem encode_valid (s : S) : L.Valid s (Blob.ofBytes (L.encode s)) := (L.encode_spec s).1

theorem encode_size (s : S) : (L.encode s).size = L.byteLength s :=
  (Blob.length_ofBytes _).symm.trans (L.encode_valid s).1

@[instance_reducible] def representative : @Representative S L.fullImage :=
  letI := L.fullImage
  ⟨L.encode, L.encode_valid⟩

@[instance_reducible] def sized (L : Static S) : @Blob.Sized S L.image :=
  @Blob.Sized.ofBytes S L.image L.bytes L.width L.encode_size

@[instance_reducible] def fullSized (L : Static S) : @Blob.Sized S L.fullImage :=
  letI := L.fullImage
  ⟨L.width, fun s => ⟨⟨_, L.encode_valid s⟩⟩, fun h => h.1⟩

@[instance_reducible] def dynSized (L : Dynamic S) : @Blob.DynSized S L.image :=
  letI := L.image
  ⟨L.byteLength, fun _ => ⟨⟨_, rfl⟩⟩, fun h => h ▸ (L.encode_valid _).1⟩

@[instance_reducible] def fullDynSized (L : Dynamic S) : @Blob.DynSized S L.fullImage :=
  letI := L.fullImage
  ⟨L.byteLength, fun s => ⟨⟨_, L.encode_valid s⟩⟩, fun h => h.1⟩

@[instance_reducible] def canonicalStruct (L : Static S) :
    @StaticStruct S L.image L.sized (@fromBytes _ L.image L.bytes) :=
    @StaticStruct.mk S L.image L.sized (@fromBytes _ L.image L.bytes)
    L rfl (fun _ => rfl) (fun h => h ▸ L.encode_valid _)

@[instance_reducible] def fullStruct (L : Static S) :
    @StaticStruct S L.fullImage L.fullSized L.representative :=
    @StaticStruct.mk S L.fullImage L.fullSized L.representative
    L rfl (fun _ => rfl) id

@[instance_reducible] def canonicalDynamicStruct (L : Dynamic S) :
    @DynamicStruct S L.image L.dynSized (@fromBytes _ L.image L.bytes) :=
    @DynamicStruct.mk S L.image L.dynSized (@fromBytes _ L.image L.bytes)
    L (fun _ => rfl) (fun _ => rfl) (fun h => h ▸ L.encode_valid _)

@[instance_reducible] def fullDynamicStruct (L : Dynamic S) :
    @DynamicStruct S L.fullImage L.fullDynSized L.representative :=
    @DynamicStruct.mk S L.fullImage L.fullDynSized L.representative
    L (fun _ => rfl) (fun _ => rfl) id

@[instance_reducible] def packedStruct (L : Static S) (h : L.plan.padding L.tailPad = []) :
    @PackedStruct S L.image :=
  @PackedStruct.mk S L.image (@Blob.Bytes.toBlobLike S L.image L.bytes) L.sized L rfl h (fun _ => rfl)

end Schema

variable {L : Schema S m}

instance : Representative (Full L) :=
  ⟨L.encode ∘ Full.value, fun x => L.encode_valid x.value⟩

instance {L : Static S} : Blob.Sized (Canonical L) :=
  Blob.Sized.ofBytes L.width fun x => L.encode_size x.value

instance {L : Static S} : Blob.Sized (Full L) :=
  ⟨L.width, fun x => ⟨⟨_, L.encode_valid x.value⟩⟩, fun h => h.1⟩

instance {L : Dynamic S} : Blob.DynSized (Canonical L) :=
  ⟨L.byteLength ∘ Canonical.value, fun _ => ⟨⟨_, rfl⟩⟩, fun h => h ▸ (L.encode_valid _).1⟩

instance {L : Dynamic S} : Blob.DynSized (Full L) :=
  ⟨L.byteLength ∘ Full.value, fun x => ⟨⟨_, L.encode_valid x.value⟩⟩, fun h => h.1⟩

end Silmaril.StructLayout
