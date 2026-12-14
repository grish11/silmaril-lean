module

public import Silmaril.Elf.CAbi.Header.Category.Defs

/-! Strict isomorphisms in Cat. Specialize P to AnyShape or Shaped.Valid
for both width restrictions and the System V restriction inside ELF64. -/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

open CategoryTheory CategoryTheory.Limits
open Silmaril.Header (SpecificObj ImagesObj Mode)

namespace Specific

variable (P : Shaped → Prop) (w : Layout)

def validIso : Cat.of Valid ≅ Cat.of (SpecificObj.satisfies Shaped AnyShape Shaped.Valid).FullSubcategory :=
  SpecificObj.restrictionIso Shaped _ _ _ fun _ => ⟨fun v => ⟨trivial, v⟩, And.right⟩

def widthIso :
    Cat.of (Obj (AtWidth P w)) ≅ Cat.of (SpecificObj.satisfies Shaped P (Width w)).FullSubcategory :=
  SpecificObj.intersectionIso Shaped P (Width w)

def sysVIso : Cat.of (Obj (AtSysV P)) ≅
    Cat.of (SpecificObj.satisfies Shaped (AtWidth P .elf64) Shaped.SystemVTarget).FullSubcategory :=
  SpecificObj.restrictionIso Shaped _ _ _ sysV_iff

theorem validIso_inclusion :
    validIso.hom.toFunctor ⋙ (SpecificObj.satisfies Shaped AnyShape Shaped.Valid).ι = fromValid := rfl

theorem widthIso_inclusion :
    (widthIso P w).hom.toFunctor ⋙ (SpecificObj.satisfies Shaped P (Width w)).ι = fromWidth P w := rfl

theorem sysVIso_inclusion :
    (sysVIso P).hom.toFunctor ⋙ (SpecificObj.satisfies Shaped (AtWidth P .elf64) Shaped.SystemVTarget).ι =
      fromSysV P := rfl

theorem valid_width :
    fromWidth Shaped.Valid w ⋙ fromValid = fromValidWidth w ⋙ fromWidth AnyShape w := rfl

theorem valid_sysV :
    fromSysV Shaped.Valid ⋙ fromValidWidth .elf64 = fromValidSysV ⋙ fromSysV AnyShape := rfl

def inclusionFullyFaithful {Q : Shaped → Prop} (e : ∀ r, P r → Q r) :
    (inclusion e).FullyFaithful := ObjectProperty.fullyFaithfulιOfLE _

def allTerminal : IsTerminal (SpecificObj.raw Shaped) := SpecificObj.rawTerminal Shaped

/-- In particular the carrier at Shaped.Valid is the same ValidHeader used in framing. -/
def viewTerminal : IsTerminal (view P) :=
  SpecificObj.terminalOfEquiv Shaped P (view P)
    ⟨fun v => ⟨v.raw, v.property⟩, fun r => ⟨r.val, r.property⟩, fun _ => rfl, fun _ => rfl⟩
    (fun _ => rfl)

end Specific

namespace Headers

variable (m : Mode) (P : Shaped → Prop) (w : Layout)

def validIso : Cat.of (Valid m) ≅
    Cat.of (ImagesObj.satisfies Shaped m AnyShape Shaped.Valid).FullSubcategory :=
  ImagesObj.restrictionIso Shaped m _ _ _ fun _ => ⟨fun v => ⟨trivial, v⟩, And.right⟩

def widthIso : Cat.of (Obj m (AtWidth P w)) ≅
    Cat.of (ImagesObj.satisfies Shaped m P (Width w)).FullSubcategory :=
  ImagesObj.intersectionIso Shaped m P (Width w)

def sysVIso : Cat.of (Obj m (AtSysV P)) ≅
    Cat.of (ImagesObj.satisfies Shaped m (AtWidth P .elf64) Shaped.SystemVTarget).FullSubcategory :=
  ImagesObj.restrictionIso Shaped m _ _ _ sysV_iff

theorem validIso_inclusion :
    (validIso m).hom.toFunctor ⋙ (ImagesObj.satisfies Shaped m AnyShape Shaped.Valid).ι = fromValid m := rfl

theorem widthIso_inclusion :
    (widthIso m P w).hom.toFunctor ⋙ (ImagesObj.satisfies Shaped m P (Width w)).ι = fromWidth m P w := rfl

theorem sysVIso_inclusion :
    (sysVIso m P).hom.toFunctor ⋙ (ImagesObj.satisfies Shaped m (AtWidth P .elf64) Shaped.SystemVTarget).ι =
      fromSysV m P := rfl

theorem valid_width :
    fromWidth m Shaped.Valid w ⋙ fromValid m = fromValidWidth m w ⋙ fromWidth m AnyShape w := rfl

theorem valid_sysV :
    fromSysV m Shaped.Valid ⋙ fromValidWidth m .elf64 = fromValidSysV m ⋙ fromSysV m AnyShape := rfl

def inclusionFullyFaithful {Q : Shaped → Prop} (e : ∀ r, P r → Q r) :
    (inclusion m e).FullyFaithful := ObjectProperty.fullyFaithfulιOfLE _

end Headers

/-- Applies to every edge of both diagrams, in each of the three morphism modes. -/
theorem toHeaders_inclusion (m : Mode) {P Q : Shaped → Prop} (e : ∀ r, P r → Q r) :
    toHeaders m P ⋙ Headers.inclusion m e = Specific.inclusion e ⋙ toHeaders m Q :=
  SpecificObj.toImages_inclusion m e

end Silmaril.Elf.CAbi.Header
