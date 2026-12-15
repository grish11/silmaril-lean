module

public import Silmaril.Machine.VirtualAddress.Pointer.Thms
public import Silmaril.Prelude.Niche.Representation

/-! # Removing null preserves the pointer word, geometry, mask and valid images. -/

@[expose] public section
namespace Silmaril.Machine.VirtualAddress.Ptr

variable {w : Width} {p : Part} {e : Endpoints}

instance : LayoutIso (NonNull (Ptr w p e true)) (Ptr w p e false) :=
  ⟨ofNonNull, toNonNull, to_ofNonNull, of_toNonNull⟩

theorem nonNull_layout :
    layoutOf (NonNull (Ptr w p e true)) = layoutOf (Ptr w p e false) := rfl

theorem nonNull_layoutIn {A : Type} (abi : A) [HasLayoutIn abi UInt64] :
    layoutIn abi (NonNull (Ptr w p e true)) = layoutIn abi (Ptr w p e false) := rfl

theorem nonNull_model :
    layoutRep (NonNull (Ptr w p e true)) = (layoutRep (Ptr w p e false)).comap ofNonNull := rfl

theorem nonNull_modelIn {A : Type} (abi : A) [HasLayoutIn abi UInt64] [HasLayoutRepIn abi UInt64] :
    layoutRepIn abi (NonNull (Ptr w p e true)) =
      (layoutRepIn abi (Ptr w p e false)).comap ofNonNull := rfl

theorem nonNull_excluded (abi : ScalarABI.Target) (b : ByteArray) :
    LayoutRep.Excluded (layoutRepIn abi (NonNull (Ptr w p e true))) b ↔
      IsNiche (NonNull (Ptr w p e true)) b :=
  LayoutRep.excluded_iff _ (by cases abi <;> rfl)
    (fun x b => Restricted.integer_agreement abi (ofNonNull x) b) b

end Silmaril.Machine.VirtualAddress.Ptr
