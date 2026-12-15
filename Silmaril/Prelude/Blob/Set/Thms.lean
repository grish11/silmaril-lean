module

public import Silmaril.Prelude.Blob.Defs
public import Silmaril.Prelude.Image.Partial.Thms

/-! # A byte language is its own set of possible images -/

@[expose] public section

namespace Silmaril

namespace BlobSet

@[ext] theorem ext {a b : BlobSet} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  cases a; cases b
  exact congrArg mk (funext fun x => propext (h x))

@[simp] theorem image_iff (s : BlobSet) (b : Blob) : Blob.IsImage s b ↔ b.out ∈ s := Iff.rfl

@[simp] theorem image_ofBytes (s : BlobSet) (x : ByteArray) :
    Blob.IsImage s (Blob.ofBytes x) ↔ x ∈ s := by simp

theorem imageEq_iff_eq (s t : BlobSet) : Blob.ImageEq s t ↔ s = t :=
  ⟨fun h => ext fun x => (image_ofBytes s x).symm.trans ((h _).trans (image_ofBytes t x)),
    fun h => h ▸ fun _ => Iff.rfl⟩

/-- Collect the images of any carrier, including ambiguous and missing states. -/
def images {S : Type _} [Blob.Image S] (s : S) : BlobSet :=
  ⟨fun x => Blob.IsImage s (Blob.ofBytes x)⟩

@[simp] theorem image_images {S : Type _} [Blob.Image S] (s : S) (b : Blob) :
    Blob.IsImage (images s) b ↔ Blob.IsImage s b := by
  change Blob.IsImage s (Blob.ofBytes b.out) ↔ _
  rw [Blob.ofBytes_out]

theorem images_eq_iff {S : Type _} {T : Type _} [Blob.Image S] [Blob.Image T] (s : S) (t : T) :
    images s = images t ↔ Blob.ImageEq s t :=
  ⟨fun h b => (image_images s b).symm.trans (h ▸ image_images t b), fun h => ext fun _ => h _⟩

theorem hasImage_iff (s : BlobSet) : Blob.HasImage s ↔ ∃ b, b ∈ s :=
  ⟨fun ⟨b, h⟩ => ⟨b.out, h⟩, fun ⟨b, h⟩ => ⟨Blob.ofBytes b, (image_ofBytes s b).2 h⟩⟩

theorem isAtom_iff (s : BlobSet) : Blob.IsAtom s ↔ ∀ {x y}, x ∈ s → y ∈ s → x = y :=
  ⟨fun h _ _ hx hy => Blob.ofBytes_inj.mp (h.unique ((image_ofBytes s _).2 hx) ((image_ofBytes s _).2 hy)),
    fun h => ⟨fun hx hy => Blob.out_inj (h hx hy)⟩⟩

def toBlobs (s : BlobSet) (h : Blob.HasImage s) : Blobs := ⟨s, (hasImage_iff s).1 h⟩
def toBlob? (s : BlobSet) (h : Blob.IsAtom s) : Blob? := ⟨s, (isAtom_iff s).1 h⟩

end BlobSet

namespace Blob

@[simp] theorem mem_toBlobSet (b : Blob) (x : ByteArray) : x ∈ b.toBlobSet ↔ b.out = x :=
  iff_of_eq (congrFun b.out_spec x).symm

theorem toBlobSet_injective : Function.Injective Blob.toBlobSet := by
  rintro ⟨a, _⟩ ⟨b, _⟩ h
  cases h
  rfl

instance canonImage_toBlobSet (b : Blob) : CanonImage b.toBlobSet b :=
  ⟨(mem_toBlobSet b _).2 rfl, fun h => out_inj ((mem_toBlobSet b _).1 h).symm⟩

def asOptional (b : Blob) : Blob? := b.toBlobSet.toBlob? (canonImage_toBlobSet b).isCanon.toIsAtom
def asNonempty (b : Blob) : Blobs := b.toBlobSet.toBlobs (canonImage_toBlobSet b).isCanon.toHasImage

end Blob

namespace BlobSet

theorem canonImage_iff (s : BlobSet) (b : Blob) : Blob.CanonImage s b ↔ s = b.toBlobSet :=
  ⟨fun h => (imageEq_iff_eq _ _).1 (fun v => (h.iff_eq v).trans
    ((Blob.canonImage_toBlobSet b).iff_eq v).symm),
    fun h => h.symm ▸ Blob.canonImage_toBlobSet b⟩

/-- Refine a singleton language without choosing or computing any bytes. -/
def toBlob (s : BlobSet) (h : Blob.IsCanon s) : Blob := ⟨s, by
  obtain ⟨b, hb⟩ := h.exists_image
  rw [(canonImage_iff s b).1 (h.toIsAtom.canonImage hb)]
  exact b.singleton⟩

@[simp] theorem toBlob_toBlobSet (s : BlobSet) (h : Blob.IsCanon s) :
    (s.toBlob h).toBlobSet = s := rfl

theorem images_canon {S : Type _} [Blob.Image S] [Blob.Canon S] (s : S) :
    images s = (Blob.toBlob s).toBlobSet :=
  (canonImage_iff _ _).mp ⟨(image_images _ _).mpr (Canon.image s).mem,
    fun h => (Canon.image s).only ((image_images _ _).mp h)⟩

end BlobSet

instance (s : Blobs) : Blob.HasImage s :=
  ⟨((BlobSet.hasImage_iff _).2 s.nonempty).exists_image⟩

/-- An inhabited language becomes a singleton once uniqueness is known. -/
def Blobs.toBlob (s : Blobs) (h : Blob.IsAtom s) : Blob :=
  s.toBlobSet.toBlob {
    exists_image := ((BlobSet.hasImage_iff _).mpr s.nonempty).exists_image
    unique := h.unique }

namespace Blob?

instance (s : Blob?) : Blob.IsAtom s := ⟨fun hx hy => Blob.out_inj (s.unique hx hy)⟩

/-- Refinement with a proof of presence requires no decision procedure. -/
def toBlob (s : Blob?) (h : Blob.HasImage s) : Blob :=
  s.toBlobSet.toBlob { exists_image := h.exists_image, unique := fun a b => Blob.out_inj (s.unique a b) }

def empty : Blob? := ⟨⟨fun _ => False⟩, fun h => h.elim⟩
instance : EmptyCollection Blob? := ⟨empty⟩
instance : Blob.NoImage empty := ⟨fun _ h => h⟩

def ofOption : Option Blob → Blob?
  | none => empty
  | some b => b.asOptional

/-- Emptiness of an arbitrary predicate is not decidable by inspection. -/
noncomputable def toOption (s : Blob?) : Option Blob :=
  open Classical in
  if h : ∃ b, Blob.IsImage s b then some h.choose else none

theorem toOption_spec (s : Blob?) (b : Blob) : Blob.IsImage s b ↔ s.toOption = some b := by
  unfold toOption; split <;> rename_i h
  · exact ⟨fun k => congrArg some (IsAtom.unique h.choose_spec k), fun e => (Option.some.inj e) ▸ h.choose_spec⟩
  · exact ⟨fun k => (h ⟨b, k⟩).elim, fun e => by cases e⟩

noncomputable instance : BlobLike? Blob? := ⟨toOption, toOption_spec⟩

theorem image_ofOption (o : Option Blob) (b : Blob) : Blob.IsImage (ofOption o) b ↔ o = some b := by
  cases o with
  | none => exact ⟨False.elim, fun e => by cases e⟩
  | some x => exact ((Blob.canonImage_toBlobSet x).iff_eq b).trans (by simp [eq_comm])

@[simp] theorem toOption_ofOption (o : Option Blob) : (ofOption o).toOption = o :=
  Option.ext fun b => (toOption_spec _ b).symm.trans (image_ofOption o b)

theorem toBlobSet_injective : Function.Injective Blob?.toBlobSet := by
  rintro ⟨a, _⟩ ⟨b, _⟩ h
  cases h
  rfl

@[simp] theorem ofOption_toOption (s : Blob?) : ofOption s.toOption = s :=
  toBlobSet_injective ((BlobSet.imageEq_iff_eq _ _).1 fun b =>
    (image_ofOption _ b).trans (toOption_spec s b).symm)

end Blob?
end Silmaril
