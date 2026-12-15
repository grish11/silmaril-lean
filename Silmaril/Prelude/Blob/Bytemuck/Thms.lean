module

public import Silmaril.Prelude.Blob.Bytemuck.Defs
import Silmaril.Proofs.Prelude.Blob.Bytemuck.UInt8
import Silmaril.Proofs.Prelude.Blob.Bytemuck.Packed
import Silmaril.Proofs.Prelude.Blob.Bytemuck.Padding
import Silmaril.Proofs.Prelude.Blob.Bytemuck.Fields
import Silmaril.Proofs.Prelude.Blob.Bytemuck.Words

@[expose] public section
namespace Silmaril.Blob

universe u v
variable {S : Type u} [Image S] [Sized S]

instance [Canon S] : NoUninit S := ⟨fun _ => inferInstance⟩

theorem NoUninit.canonical [NoUninit S] (s : S) : IsCanon s :=
  { toHasImage := Sized.inhabitedImage s, toIsAtom := NoUninit.unique s }

theorem NoUninit.no_variation [NoUninit S] (s : S) (i : Fin (width S)) : ¬ VariesAt s i :=
  fun ⟨_, _, ha, hb, ne⟩ => ne (congrArg (fun b : Blob => b.out[i.val]?) ((unique s).unique ha hb))

instance [NoUninit S] : ConstantPadding S :=
  ⟨fun s t i => iff_of_false (NoUninit.no_variation s i) (NoUninit.no_variation t i)⟩

instance {n : Nat} : ConstantPadding (Padding n) := ⟨fun _ _ _ => Iff.rfl⟩

theorem AnyBitPattern.atWidth [AnyBitPattern S] [Nonempty S]
    (b : Blob) (h : length b = width S) : ∃ s : S, IsImage s b :=
  AnyBitPattern.covers b ((fixed_support _).mpr ⟨inferInstance, h.symm⟩)

instance [Nonempty S] [AnyBitPattern S] : Zeroable S :=
  ⟨AnyBitPattern.atWidth _ (length_zero _)⟩

theorem Pod.ofPattern [Bytes S] [AnyBitPattern S] : Pod S := ⟨⟩

theorem Pod.surjective [Bytes S] [Pod S] [Nonempty S]
    (b : ByteArray) (h : b.size = width S) : ∃ s : S, bytes s = b := by
  obtain ⟨s, hs⟩ := AnyBitPattern.atWidth (S := S) (ofBytes b) ((length_ofBytes b).trans h)
  exact ⟨s, Blob.ofBytes_inj.mp ((Bytes.spec s).only hs).symm⟩

instance : AnyBitPattern UInt8 := ⟨Proofs.Blob.Bytemuck.uint8Pattern⟩
instance : Pod UInt8 := Pod.ofPattern

theorem uint8Range (n : Int) :
    (∃ x : UInt8, (x.toNat : Int) = n) ↔ 0 ≤ n ∧ n ≤ 255 :=
  Proofs.Blob.Bytemuck.uint8Range n

instance : Contiguous UInt8 UInt8 (fun x => x.toNat) where
  lower := 0
  upper := 255
  ordered := by decide
  code := id
  sameImage _ _ := Iff.rfl
  faithful _ _ h := UInt8.toNat_inj.mp (Int.ofNat.inj h)
  distinct _ _ h := congrArg (fun b : ByteArray => b[0]!) h
  injective _ _ h := h
  range_eq := uint8Range

instance {n : Nat} : AnyBitPattern (Padding n) :=
  ⟨fun _ h => ⟨⟨⟩, ((fixed_support _).mp h).2.symm⟩⟩

instance {n : Nat} : Inhabited (FixedBytes n) :=
  ⟨⟨zeros n, (length_ofBytes _).symm.trans (length_zero n)⟩⟩

instance {n : Nat} : AnyBitPattern (FixedBytes n) :=
  ⟨fun b h => ⟨⟨b.out, ((fixed_support _).mp h).2.symm⟩, (Blob.ofBytes_out b).symm⟩⟩

instance {n : Nat} : Pod (FixedBytes n) := Pod.ofPattern

instance : NoUninit (Padding 0) :=
  ⟨fun _ => ⟨fun ha hb => ((length_eq_zero_iff _).mp ha).trans ((length_eq_zero_iff _).mp hb).symm⟩⟩

theorem padding_not_noUninit : ¬ NoUninit (Padding 1) := fun h => by
  have eq := (h.unique ⟨⟩).unique (length_ofBytes (uint8Bytes 0)) (length_ofBytes (uint8Bytes 1))
  exact (by decide : uint8Bytes 0 ≠ uint8Bytes 1) (Blob.ofBytes_inj.mp eq)

variable {I : Type v} [Image I] [Sized I] [Bytes I] {rank : I → Int}

theorem Contiguous.width_eq (c : Contiguous S I rank) : width S = width I := by
  obtain ⟨s, _⟩ := (c.range_eq c.lower).mpr ⟨Int.le_refl _, c.ordered⟩
  obtain ⟨b, h⟩ := (Sized.inhabitedImage s).exists_image
  exact (Sized.size_eq h).symm.trans (Sized.size_eq ((c.sameImage s b).mp h))

/-- An explicit lift so two choices of integer carrier never compete. -/
@[instance_reducible] def Contiguous.provider (c : Contiguous S I rank) : Bytes S where
  bytes s := bytes (c.code s)
  spec s := ⟨(c.sameImage s _).mpr (Bytes.spec _).mem,
    fun h => (Bytes.spec _).only ((c.sameImage s _).mp h)⟩

variable {T : Type v} [Image T] [Sized T]

instance [NoUninit S] [NoUninit T] : NoUninit (S × T) :=
  Proofs.Blob.Bytemuck.pairUnique

instance [NoUninit S] {n : Nat} : NoUninit (Vector S n) :=
  Proofs.Blob.Bytemuck.vectorUnique n

instance [Zeroable S] [Zeroable T] : Zeroable (S × T) :=
  Proofs.Blob.Bytemuck.pairZero

instance [Zeroable S] {n : Nat} : Zeroable (Vector S n) :=
  Proofs.Blob.Bytemuck.vectorZero n

instance [ConstantPadding S] [ConstantPadding T] : ConstantPadding (S × T) :=
  Proofs.Blob.Bytemuck.pairPadding

instance [ConstantPadding S] {n : Nat} : ConstantPadding (Vector S n) :=
  Proofs.Blob.Bytemuck.vectorPadding n

instance [AnyBitPattern S] [AnyBitPattern T] : AnyBitPattern (S × T) :=
  Proofs.Blob.Bytemuck.pair

instance [AnyBitPattern S] {n : Nat} : AnyBitPattern (Vector S n) :=
  Proofs.Blob.Bytemuck.vector n

instance [Bytes S] [Bytes T] [Pod S] [Pod T] : Pod (S × T) := Pod.ofPattern

instance [Bytes S] [Pod S] {n : Nat} : Pod (Vector S n) := Pod.ofPattern

instance : AnyBitPattern UInt16 := Proofs.Blob.Bytemuck.uint16
instance : Pod UInt16 := Pod.ofPattern

instance : AnyBitPattern UInt32 := Proofs.Blob.Bytemuck.uint32
instance : Pod UInt32 := Pod.ofPattern

instance : AnyBitPattern UInt64 := Proofs.Blob.Bytemuck.uint64
instance : Pod UInt64 := Pod.ofPattern

end Silmaril.Blob
