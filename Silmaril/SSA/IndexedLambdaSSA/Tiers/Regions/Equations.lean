module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relabel
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Selected

/-! # Exact native and finite-arity region equations -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic
open IndexedProducts (Split)

variable {τ ε : Type} [TypeFormers τ] {p : Profile} {P Q S : InstrSig τ ε} {i : Native.NativeIndex τ}

abbrev Endpoint (P : InstrSig τ ε) (i : Native.NativeIndex τ) := Binary P i.ctx i.exits

def forget (a : Endpoint P i) : Native.RegionSide P i := ⟨a.1, a.2.toHasType⟩

theorem forget_surjective : Function.Surjective (forget : Endpoint P i → _) := by
  rintro ⟨r, h⟩
  obtain ⟨d⟩ := LambdaSSA.Region.Derivation.ofHasType h
  exact ⟨⟨r, d⟩, rfl⟩

theorem forget_map (g : P ⟶ Q) (a : Endpoint P i) :
    forget (i := i) (Binary.map g a) = Native.mapRegionSide g (forget a) :=
  Subtype.ext (Binary.map_code g a)

abbrev Sentence (P : InstrSig τ ε) := Σ i, Endpoint P i × Endpoint P i

def Sentence.map (g : P ⟶ Q) (e : Sentence P) : Sentence Q :=
  ⟨e.1, Binary.map g e.2.1, Binary.map g e.2.2⟩

def Sentence.forget (e : Sentence P) : Native.RegionEquation P :=
  ⟨e.1, Regions.forget e.2.1, Regions.forget e.2.2⟩

theorem Sentence.forget_surjective : Function.Surjective (Sentence.forget (P := P)) := by
  rintro ⟨i, a, b⟩
  obtain ⟨x, rfl⟩ := Regions.forget_surjective a
  obtain ⟨y, rfl⟩ := Regions.forget_surjective b
  exact ⟨⟨i, x, y⟩, rfl⟩

theorem Sentence.forget_map (g : P ⟶ Q) (e : Sentence P) :
    (e.map g).forget = Native.mapRegionEquation g e.forget := by
  simp only [map, forget, Native.mapRegionEquation, Regions.forget_map]

theorem Sentence.map_id (e : Sentence P) : e.map (𝟙 P) = e := by
  simp only [map, Binary.map_id]

theorem Sentence.map_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : Sentence P) :
    e.map (f ≫ g) = (e.map f).map g := by
  simp only [map, Binary.map_comp]

def sentences : InstrSig τ ε ⥤ Type where
  obj := Sentence
  map g := ↾(Sentence.map g)
  map_id _ := ConcreteCategory.hom_ext _ _ (Sentence.map_id)
  map_comp f g := ConcreteCategory.hom_ext _ _ (Sentence.map_comp f g)

variable (p P i)

/-- Keep a surface typing proof as well as the specified derivation of the
expanded code. The two checks have the same inputs and ordered exits. -/
abbrev Side := Selected (Institution.regionSplit p P i) (forget (P := P) (i := i))

def split : Split (Side p P i) (Endpoint P i) := Selected.split _ _

def equations : Tiers.Equation (split p P) ≃ Sentence P := Tiers.equations (split p P)

variable {p P i}

def select (r : Institution.RegionSide p P i) (d : LambdaSSA.Region.Derivation P.Instr i.exits i.ctx r.val.expand) :
    Side p P i :=
  ⟨r, ⟨r.val.expand, d⟩, rfl⟩

/-- Every independently typed spelling admits a selected derivation. -/
theorem exists_selection (r : Institution.RegionSide p P i) : ∃ a : Side p P i, a.term = r := by
  obtain ⟨d⟩ := LambdaSSA.Region.Derivation.ofHasType r.property.expand
  exact ⟨select r d, rfl⟩

def map (g : P ⟶ Q) (a : Side p P i) : Side p Q i where
  term := Institution.RegionSide.map g a.term
  native := Binary.map g a.native
  agrees := (Subtype.ext (Region.expand_mapInstr g.instr a.term.val)).trans
    ((congrArg (Native.mapRegionSide g) a.agrees).trans (forget_map g a.native).symm)

def equate (a b : Side p P i) := Tiers.equate (split p P) a b

/-- Dropping evidence recovers the pre-existing indexed equation, including
the class of the original spelling on each side. -/
theorem forget_equate (a b : Side p P i) :
    (equations p P (equate a b)).forget = Institution.regionEquations p P (a.term.equate b.term) :=
  congrArg₂ (fun x y => (⟨i, x, y⟩ : Native.RegionEquation P)) a.agrees.symm b.agrees.symm

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
