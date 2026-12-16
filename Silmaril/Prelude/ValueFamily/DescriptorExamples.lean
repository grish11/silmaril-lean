module
import Silmaril.Prelude.ValueFamily.Slots
namespace Silmaril.ValueFamily.DescriptorExamples

structure Reading where
  n : UInt64
abbrev Reading.FieldFamily : Descriptor Reading "field" := .mk
instance : FamilyClass (Descriptor Reading "field") := .const _ Unit (fun _ => UInt64)
instance : LabelsFamilyClass (Descriptor Reading "field") where
  labels _ := ⟨fun _ => some "seq"⟩
instance : OrderedFamilyClass (Descriptor Reading "field") where
  ordered _ := ⟨1, fun _ => 0, fun _ => (), fun _ => rfl, fun i => by omega⟩
instance : GetField Reading Reading.FieldFamily := ⟨fun _ r => r.n⟩
instance : SlotMap Reading.FieldFamily (.single "seq" UInt64) :=
  ⟨rfl, fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩

def readAt {Fam T : Type _} [FamilyClass Fam] [OrderedFamilyClass Fam] (f : Fam)
    [GetField T f] (j : Fin (Ordered.count f)) (x : T) : El f (fromFin f j) :=
  getField f (fromFin f j) x
example : readAt Reading.FieldFamily (0 : Fin 1) (Reading.mk 42) = (42 : UInt64) := rfl

end Silmaril.ValueFamily.DescriptorExamples
