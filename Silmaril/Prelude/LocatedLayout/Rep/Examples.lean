module

import Silmaril.Prelude.LocatedLayout.Rep.Thms
import Silmaril.Prelude.LayoutRep.Thms

/-! A two-byte tag with an unconstrained reserved byte. -/

namespace Silmaril.LocatedLayout.Examples

open LayoutRep
open ScalarABI (Target)

structure Tag where
  code : UInt8

instance : HasLayoutIn Target.x86_64SysV Tag := ⟨Layout.ofSizeAlign 2 2⟩

def bytes (x : Tag) : ByteArray := ⟨#[x.code, 0]⟩
def model : LayoutRep.Fixed Tag (layoutOf Tag) :=
  .ofMasked _ bytes (fun _ => rfl) (fun _ k => k == 0)

instance : HasLayoutRep Tag := ⟨model⟩
instance : HasLayoutRepIn Target.x86_64SysV Tag := ⟨model⟩
instance : Selector (layoutRep Tag) := ⟨bytes, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩
instance : Selector (layoutRepIn Target.x86_64SysV Tag) :=
  inferInstanceAs (Selector (layoutRep Tag))

example (x : CacheAligned Tag) (b : ByteArray) :
    (layoutRep (CacheAligned Tag)).valid x b ↔ model.valid x.value b := Iff.rfl

example (x : CacheAligned Tag) :
    Selector.encode (M := layoutRep (CacheAligned Tag)) x = bytes x.value := rfl

example (x : Unaligned Tag) :
    Selector.encode (M := layoutRepIn Target.x86_64SysV (Unaligned Tag)) x = bytes x.value := rfl

example (x : Unaligned Tag) : (layoutRep (Unaligned Tag)).padding x 1 = true := rfl
example (x : CacheAligned Tag) : (layoutRep (CacheAligned Tag)).meaningful x 2 = false := rfl
example : LayoutIso (CacheAligned Tag) Tag := inferInstance
example : (Realigned.iso .minimum (.boundary .cacheLine) Tag).stronger :=
  fun _ => minimum_stronger _ _
example : (Realigned.isoIn .maximum (.bytes 1) Target.x86_64SysV Tag).weaker :=
  fun _ => maximum_weaker _ _

-- A reserved byte admits every filling. Marking it is sound but imprecise.
inductive Reserved where | slot
instance : HasLayout Reserved := ⟨.packed 1⟩

def conservative : LayoutRep.Fixed Reserved (layoutOf Reserved) where
  valid _ b := b.size = 1
  mask _ _ := true
  nonempty _ := ⟨⟨#[0]⟩, rfl⟩
  size_eq h := h
  padding_irrel h hs _ := hs.trans h

example : ¬ ((Realigned.iso .minimum (.boundary .page) Reserved).pull conservative).Precise := by
  intro p
  obtain ⟨_, _, ha, hs, _, hb⟩ := (LayoutOnlyIso.pull_precise_iff _ _).mp p .slot 0 rfl
  exact hb (hs.trans ha)

end Silmaril.LocatedLayout.Examples
