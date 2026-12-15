module

public import Silmaril.Prelude.LayoutRep.Struct.Defs
public import Silmaril.Prelude.StructLayout.Recovery.Thms
import Silmaril.Proofs.Prelude.LayoutRep.Struct

/-! # Exact schema images with translated masks -/

@[expose] public section
namespace Silmaril.LayoutRep

open StructLayout

variable {S : Type} {m : Mode} {L : Schema S m} {x : S} {a b : ByteArray}

/-- Conservative policy for an opaque field. This by itself proves
nothing about which bytes of the field are essential. -/
def FieldMask.retainAll (f : Field S m) : FieldMask f :=
  ⟨fun _ _ => true, fun hv hs ha => (agree_all hs ha) ▸ hv⟩

theorem FieldMask.determined_of_bytes {f : Field S m} (F : FieldMask f)
    (bytes : @Blob.Bytes f.Ty f.image) : F.Determined := by
  intro x a b ha hb i _ _
  have spec := @Blob.Bytes.spec _ f.image bytes (f.get x)
  rw [Blob.ofBytes_inj.mp ((spec.only ha).trans (spec.only hb).symm)]

theorem uniqueFields_of_bytes (bytes : ∀ i, @Blob.Bytes (L.field i).Ty (L.field i).image)
    (s : S) : L.UniqueFields s := by
  intro i v h
  have spec := @Blob.Bytes.spec _ (L.field i).image (bytes i) ((L.field i).get s)
  exact (spec.only h).trans (spec.only ((L.field i).encode_valid s)).symm

namespace Members

variable (fs : Members L)

theorem padding_irrel (hv : L.Valid x (Blob.ofBytes a))
    (hs : b.size = a.size) (ha : Agree (fs.mask x) a b) : L.Valid x (Blob.ofBytes b) :=
  Proofs.Prelude.LayoutRep.padding_irrel fs hv hs ha

/-- All valid schema images, including every allowed filling of the gaps. -/
def model : Model S (schemaGeometry L) where
  valid x b := L.Valid x (Blob.ofBytes b)
  mask := fs.mask
  nonempty x := ⟨L.encode x, L.encode_valid x⟩
  size_eq h := (Blob.length_ofBytes _).symm.trans h.1
  padding_irrel := fs.padding_irrel

instance selector : Selector fs.model := ⟨L.encode, L.encode_valid⟩

theorem determined (h : ∀ i, (fs i).Determined)
    (ha : fs.model.valid x a) (hb : fs.model.valid x b) : Agree (fs.mask x) a b :=
  Proofs.Prelude.LayoutRep.determined fs h ha hb

theorem precise (h : ∀ i, (fs i).Determined) : fs.model.Precise := by
  intro x i hm
  obtain ⟨hi, mask⟩ := Bool.and_eq_true_iff.mp hm
  exact fs.model.essential_of_unique_at (of_decide_eq_true hi) (fun _ _ ha hb =>
    fs.determined h ha hb i ((fs.model.size_eq ha).symm ▸ of_decide_eq_true hi) mask)

/-- Outer packing alone is insufficient. Here each captured field image
must also be unique. -/
theorem noPadding (unique : ∀ x, L.UniqueFields x)
    (gaps : ∀ x, (L.planFor x).padding L.tailPad = []) : fs.model.NoPadding :=
  fs.model.noPadding_of_unique fun x _ _ ha hb =>
    Blob.ofBytes_inj.mp ((L.unique_image ha (unique x) (gaps x)).trans
      (L.unique_image hb (unique x) (gaps x)).symm)

/-- A fixed schema has a width even on an empty carrier. -/
def fixed {L : Static S} (fs : Members L) : Fixed S (staticGeometry L) := fs.model

instance {L : Static S} (fs : Members L) : Selector fs.fixed := fs.selector

end Members
end Silmaril.LayoutRep
