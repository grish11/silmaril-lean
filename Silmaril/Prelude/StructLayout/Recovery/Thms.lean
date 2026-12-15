module

public import Silmaril.Prelude.StructLayout.Projection.Thms
import Silmaril.Proofs.Prelude.StructLayout.Recovery

/-! # Exact relational projection, padding replacement and reconstruction -/

@[expose] public section

namespace Silmaril.StructLayout

variable {S T : Type} {m : Mode} {L : Schema S m} {get : S → T}

/-- Projection of the full image set is exactly the getter's image set. -/
theorem Getter.image_iff [Blob.Image T] [Representative T] (g : Getter L get) (s : S) (a : Blob) :
    Blob.IsImage (get s) a ↔ ∃ b, L.Valid s b ∧ Blob.segment (g.span s) b a :=
  Proofs.Prelude.StructLayout.image_iff g s a

namespace Schema

variable (L) {s : S} {b : ByteArray}

/-- Replace all outer gaps with independent exact-length buffers. -/
theorem repad_spec (h : L.Valid s (Blob.ofBytes b)) (pad : Span → ByteArray)
    (hp : ∀ g ∈ (L.planFor s).padding L.tailPad, (pad g).size = g.length) :
    let c := L.repad s b pad
    L.Valid s (Blob.ofBytes c) ∧
      (∀ i, Blob.segment? (L.span s i) c = Blob.segment? (L.span s i) b) ∧
      (∀ g ∈ (L.planFor s).padding L.tailPad, Blob.segment? g c = some (pad g)) :=
  Proofs.Prelude.StructLayout.repad_spec L h pad hp

/-- All original field and gap slices together recover the buffer. -/
theorem repad_self (h : b.size = L.byteLength s) :
    L.repad s b (fun g => b.extract g.start g.stop) = b :=
  Proofs.Prelude.StructLayout.repad_self L h

/-- Characterize the canonical buffer, including any nested representation choices. -/
theorem eq_encode_iff :
    b = L.encode s ↔ b.size = L.byteLength s ∧
      (∀ i, Blob.segment? (L.span s i) b = some ((L.field i).encode s)) ∧
      (∀ g ∈ (L.planFor s).padding L.tailPad, Blob.segment? g b = some (Blob.zeros g.length)) :=
  ⟨fun h => h.symm ▸ ⟨L.encode_size s, fun i => (L.encode_spec s).2.1 _ _ (L.row_mem _ i),
    (L.encode_spec s).2.2⟩, fun ⟨len, hd, hp⟩ => Proofs.Prelude.StructLayout.eq_encode L len hd hp⟩

/-- No field of this state has an alternate representation. -/
def UniqueFields (s : S) : Prop :=
  ∀ i v, (L.field i).Valid s v → v = Blob.ofBytes ((L.field i).encode s)

theorem unique_image {a : Blob} (h : L.Valid s a) (hd : L.UniqueFields s)
    (hp : (L.planFor s).padding L.tailPad = []) : a = Blob.ofBytes (L.encode s) :=
  Proofs.Prelude.StructLayout.unique_image L h hd hp

/-- Any nonempty gap list admits at least two representations. -/
theorem alternate (hp : (L.planFor s).padding L.tailPad ≠ []) :
    ∃ c : ByteArray, L.Valid s (Blob.ofBytes c) ∧ c ≠ L.encode s :=
  Proofs.Prelude.StructLayout.alternate L hp

/-- The two independent obstructions to canonicality are gaps and field ambiguity. -/
theorem singleton_iff :
    Blob.CanonImage (Full.mk (L := L) s) (Blob.ofBytes (L.encode s)) ↔
      L.UniqueFields s ∧ (L.planFor s).padding L.tailPad = [] :=
  ⟨fun h => ⟨Proofs.Prelude.StructLayout.unique_fields L (fun _ => h.only),
    Proofs.Prelude.StructLayout.no_padding L (fun _ => h.only)⟩,
    fun ⟨hd, hp⟩ => ⟨L.encode_valid s, fun h => L.unique_image h hd hp⟩⟩

/-- Promote the existing full interpretation without changing its image relation. -/
@[instance_reducible] def fullBytes (hd : ∀ s, L.UniqueFields s)
    (hp : ∀ s, (L.planFor s).padding L.tailPad = []) : @Blob.Bytes S L.fullImage :=
  letI := L.fullImage
  ⟨L.encode, fun s => ⟨L.encode_valid s, fun h => L.unique_image h (hd s) (hp s)⟩⟩

@[instance_reducible] def fullPackedStruct (L : Static S) (hd : ∀ s, L.UniqueFields s)
    (hp : L.plan.padding L.tailPad = []) : @PackedStruct S L.fullImage :=
  @PackedStruct.mk S L.fullImage (@Blob.Bytes.toBlobLike S L.fullImage (L.fullBytes hd (fun _ => hp)))
    L.fullSized L rfl hp (fun _ => rfl)

end Schema

/-- Opt in to the executable provider when only the packed trait was installed. -/
@[instance_reducible] def PackedStruct.bytes [Blob.Image S] [p : PackedStruct S] : Blob.Bytes S :=
  ⟨p.layout.encode, fun s => p.encode_eq s ▸ @Canon.image S Blob _ p.toBlobLike.toCanon s⟩

/-- Inherited canonicality and encoding agreement give the projection law. -/
theorem PackedStruct.valid [Blob.Image S] [p : PackedStruct S] {s : S} {b : Blob}
    (h : Blob.IsImage s b) : p.layout.Valid s b := by
  rw [(p.toBlobLike.toCanon.spec s b).mp h, p.encode_eq]
  exact p.layout.encode_valid s

end Silmaril.StructLayout
