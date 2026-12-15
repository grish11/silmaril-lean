module

public import Silmaril.Prelude.Niche.CWidth
public import Silmaril.Prelude.Niche.Layout
public import Silmaril.Prelude.Niche.Thms
public import Silmaril.Prelude.LayoutRep.Scalar

/-! # Excluded patterns for fixed layout models

Only transport a Blob exclusion to a model whose admitted images agree.
Restrictions inherit the parent's model. In particular, an arbitrary model
is never inferred from an integer's width or alignment alone.
-/

@[expose] public section
namespace Silmaril

open LayoutRep ScalarABI
universe u v
variable {T : Type u} {A : Type v}

/-- A width-correct pattern outside the union of a model's valid images. -/
def LayoutRep.Excluded {l : Layout} (m : Fixed T l) (b : ByteArray) : Prop :=
  b.size = l.size ∧ ∀ x, ¬m.valid x b

theorem LayoutRep.excluded_iff [Blob.Image T] [Blob.Sized T] {l : Layout}
    (m : Fixed T l) (hw : l.size = Blob.width T)
    (agree : ∀ x b, m.valid x b ↔ Blob.IsImage x (Blob.ofBytes b)) (b : ByteArray) :
    Excluded m b ↔ IsNiche T b := by
  simp only [Excluded, IsNiche, hw, agree]

namespace Restricted

variable {p : T → Prop}

instance [HasLayout T] [HasLayoutRep T] : HasLayoutRep (Restricted T p) :=
  ⟨(layoutRep T).comap value⟩

instance (abi : A) [HasLayoutIn abi T] [HasLayoutRepIn abi T] :
    HasLayoutRepIn abi (Restricted T p) := ⟨(layoutRepIn abi T).comap value⟩

instance [HasLayout T] [HasLayoutRep T] [s : Selector (layoutRep T)] :
    Selector (layoutRep (Restricted T p)) := s.comap value

instance (abi : A) [HasLayoutIn abi T] [HasLayoutRepIn abi T] [s : Selector (layoutRepIn abi T)] :
    Selector (layoutRepIn abi (Restricted T p)) := s.comap value

instance [HasPackedLayout T] : HasPackedLayout (Restricted T p) where
  layout := HasPackedLayout.layout T
  model := (HasPackedLayout.model (T := T)).comap value
  noPadding := Model.noPadding_comap _ HasPackedLayout.noPadding value

instance [HasPackedLayout T] [s : Selector (HasPackedLayout.model (T := T))] :
    Selector (HasPackedLayout.model (T := Restricted T p)) := s.comap value

instance [HasLayout T] [HasLayoutRep T] [HasPackedLayout T] [IsPacked T] :
    IsPacked (Restricted T p) := ⟨IsPacked.layout_eq (T := T), fun x b => IsPacked.valid_iff x.value b⟩

section Integer
variable {W : Type} {accept : W → Prop} [Blob.Image W] [Blob.Bytes W] [Blob.Sized W]
    [ByteStruct.IntegerLE W] (abi : Target) [HasLayoutIn abi W] [IntegerWidth abi W]

theorem integer_agreement (x : Restricted W accept) (b : ByteArray) :
    (layoutRepIn abi (Restricted W accept)).valid x b ↔ Blob.IsImage x (Blob.ofBytes b) :=
  (((Blob.Bytes.spec x).iff_eq _).trans Blob.ofBytes_inj).symm

theorem integer_excluded (b : ByteArray) :
    Excluded (layoutRepIn abi (Restricted W accept)) b ↔ IsNiche (Restricted W accept) b :=
  excluded_iff (layoutRepIn abi (Restricted W accept))
    (IntegerWidth.eq (t := abi) (T := W)).symm (integer_agreement abi) b

end Integer
end Restricted

namespace ScalarChar

instance (abi : Target) : HasLayoutRepIn abi Char := ⟨(layoutRepIn abi UInt32).comap Char.val⟩
instance (abi : Target) : Selector (layoutRepIn abi Char) := ⟨Blob.bytes, fun _ => rfl⟩

instance : HasLayoutRep Char := ⟨layoutRepIn Target.x86_64SysV Char⟩
instance : Selector (layoutRep Char) := ⟨Blob.bytes, fun _ => rfl⟩
instance : HasPackedLayout Char :=
  .ofDefault (Model.noPadding_comap _ (integer_noPadding Target.x86_64SysV) Char.val)
instance : Selector (HasPackedLayout.model (T := Char)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : IsPacked Char := ⟨rfl, fun _ _ => Iff.rfl⟩

theorem agreement (abi : Target) (c : Char) (b : ByteArray) :
    (layoutRepIn abi Char).valid c b ↔ Blob.IsImage c (Blob.ofBytes b) :=
  (((Blob.Bytes.spec c).iff_eq _).trans Blob.ofBytes_inj).symm

theorem excluded (abi : Target) (b : ByteArray) :
    Excluded (layoutRepIn abi Char) b ↔ IsNiche Char b :=
  excluded_iff _ rfl (agreement abi) b

end ScalarChar
end Silmaril
