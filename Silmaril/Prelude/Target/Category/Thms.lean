module

public import Silmaril.Prelude.Target.Spelling.Thms
public import Silmaril.Prelude.Image.Category.Thms

/-! # Target carriers over the raw triple and over a compiler's supported triples -/

@[expose] public section
namespace Silmaril.Target

open CategoryTheory

/-- Target objects have a single projection to the raw triple. -/
abbrev Obj := Image.SpecificObj Triple

/-- Expose the underlying carrier to typeclass search. -/
abbrev Obj.of (T : Type) [IsTarget T] : Obj :=
  ⟨@Image.SpecificBundle.mk _ T (Image.ofFn triple) (Canon.ofFn triple), fun _ => trivial⟩

/-- Definitionally the raw terminal object. It carries no compiler identity. -/
abbrev Obj.root : Obj := Obj.of Triple

abbrev Obj.toRoot (X : Obj) : X ⟶ Obj.root := Image.SpecificObj.toRaw Triple X

def Supported (f : Family) (r : Triple) : Prop := (fromTriple? f r).isSome

theorem X86Linux.supportedTriple {f} (t : X86Linux f) : Supported f (triple t) := by
  simp [Supported]

abbrev linux (f : Family) : Image.SpecificObj Triple (Supported f) :=
  ⟨⟨X86Linux f⟩, X86Linux.supportedTriple⟩

/-- The inverse uses the recognizer, with evidence that it succeeds. -/
def linuxEquiv (f : Family) : X86Linux f ≃ {r // Supported f r} where
  toFun t := ⟨triple t, t.supportedTriple⟩
  invFun r := (fromTriple? f r.val).get r.property
  left_inv t := Option.some.inj ((Option.some_get _).trans (fromTriple?_triple t))
  right_inv r := Subtype.ext ((fromTriple?_eq_some _ _).1 (Option.some_get r.property).symm)

def linuxIso (f : Family) : linux f ≅ Image.SpecificObj.restricted Triple (Supported f) :=
  Image.SpecificObj.isoRestricted Triple (Supported f) (linux f) (linuxEquiv f) fun _ => rfl

/-- The concrete carrier is terminal over its own supported domain. -/
def linuxTerminal (f : Family) : Limits.IsTerminal (linux f) :=
  (Image.SpecificObj.restrictedTerminal Triple (Supported f)).ofIso (linuxIso f).symm

abbrev spellings (f : Family) : Image.ImagesObj Triple .exact :=
  ⟨⟨Spelling f⟩, fun _ _ _ => trivial⟩

abbrev optionalLinux (f : Family) : Image.ImagesObj Triple .exact :=
  ⟨⟨Image.Optional (X86Linux f)⟩, fun _ _ _ => trivial⟩

theorem Spelling.normalize_exact {f} (s : Spelling f) (r : Triple) :
    IsImage s r ↔ IsImage (Image.Optional.mk s.normalize?) r := by
  change s.normalize?.map triple = some r ↔ _
  cases s.normalize? <;> simp [IsImage, eq_comm]

/-- This arrow preserves and reflects membership even when the input has no image. -/
def normalize (f : Family) : spellings f ⟶ optionalLinux f :=
  ObjectProperty.homMk ⟨fun s => ⟨s.normalize?⟩, Spelling.normalize_exact⟩

/-- Within one compiler family a scalar table can describe several raw triples, or none. -/
abbrev scalarTables (f : Family) : Image.ImagesObj Triple .preserve (Supported f) :=
  ⟨@Image.ImagesBundle.mk _ _ ScalarABI.Target
    ⟨fun a r => ∃ t : X86Linux f, t.scalar = a ∧ triple t = r⟩,
   fun _ _ ⟨t, _, eq⟩ => eq ▸ t.supportedTriple⟩

/-- Passing to the untagged table preserves membership but can add other triples. -/
def toScalar (f : Family) : Image.SpecificObj.asImages .preserve (linux f) ⟶ scalarTables f :=
  ObjectProperty.homMk ⟨X86Linux.scalar, fun t _ e => ⟨t, rfl, e.symm⟩⟩

end Silmaril.Target
