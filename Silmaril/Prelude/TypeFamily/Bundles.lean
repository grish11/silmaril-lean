module

public import Silmaril.Prelude.TypeFamily.Models

/-! # Bundled interpretations and their forgetful maps -/

@[expose] public section
namespace Silmaril.TypeFamily

universe i u a b c

/-- One carrier with a fixed representation at each profile. -/
structure Bundle (P : Type a) where
  El : Type u
  rep : P → Fixed El

abbrev Default := Bundle.{u} Unit
abbrev Both (A : Type a) := Bundle.{u} (Option A)

/-- A default determined by an actual member of the ABI vocabulary. -/
structure Chosen (A : Type a) extends Bundle.{u} A where
  defaultABI : A

variable {ι : Type i} {P : Type a} {Q : Type b} {R : Type c}

instance : CoeSort (Bundle.{u} P) (Type u) := ⟨Bundle.El⟩
instance : CoeSort (Chosen.{u} P) (Type u) := ⟨fun X => X.El⟩

def family (xs : ι → Bundle.{u} P) : TypeFamily ι := ⟨fun i => (xs i).El⟩

namespace Bundle

def ofType (T : Type u) [HasLayout T] [HasLayoutRep T] : Default :=
  ⟨T, fun _ => Fixed.ofType T⟩

def inABIs (P : Type a) (T : Type u) [∀ p : P, HasLayoutIn p T]
    [∀ p : P, HasLayoutRepIn p T] : Bundle P :=
  ⟨T, fun p => Fixed.inABI p T⟩

variable (X : Bundle.{u} P)

/-- A default may differ from *every* explicit interpretation. -/
def withDefault (d : Fixed X.El) : Both P :=
  ⟨X.El, fun p => Option.elim p d X.rep⟩

def restrict (f : Q → P) : Bundle Q := ⟨X.El, X.rep ∘ f⟩

@[simp] theorem restrict_id : X.restrict id = X := rfl

theorem restrict_comp (f : Q → P) (g : R → Q) :
    (X.restrict f).restrict g = X.restrict (f ∘ g) := rfl

end Bundle

def Both.default (X : Both P) : Default := X.restrict (fun _ => none)
def Both.abis (X : Both P) : Bundle P := X.restrict some

@[simp] theorem Bundle.withDefault_default (X : Bundle P) (d : Fixed X.El) :
    (X.withDefault d).default.rep () = d := rfl

@[simp] theorem Bundle.withDefault_abis (X : Bundle P) (d : Fixed X.El) :
    (X.withDefault d).abis = X := rfl

def Chosen.both (X : Chosen P) : Both P :=
  X.toBundle.restrict (fun p => p.getD X.defaultABI)

@[simp] theorem Chosen.default_rep (X : Chosen P) :
    X.both.default.rep () = X.rep X.defaultABI := rfl

@[simp] theorem Chosen.abis_eq (X : Chosen P) : X.both.abis = X.toBundle := rfl

namespace Bundle

/-- Arrows preserve observations of *values*. Empty carriers make no
observations. No global equality of object layouts is imposed. -/
structure Hom (X Y : Bundle.{u} P) where
  map : X.El → Y.El
  layout_eq : ∀ p (_ : X.El), (X.rep p).layout = (Y.rep p).layout
  valid_iff : ∀ p x b, (X.rep p).model.valid x b ↔ (Y.rep p).model.valid (map x) b
  meaningful_eq : ∀ p x i, (X.rep p).model.meaningful x i = (Y.rep p).model.meaningful (map x) i

namespace Hom

variable {W X Y Z : Bundle.{u} P}

def id (X : Bundle P) : Hom X X :=
  ⟨_root_.id, fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => rfl⟩

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  map := g.map ∘ f.map
  layout_eq p x := (f.layout_eq p x).trans (g.layout_eq p (f.map x))
  valid_iff p x b := (f.valid_iff p x b).trans (g.valid_iff p (f.map x) b)
  meaningful_eq p x i := (f.meaningful_eq p x i).trans (g.meaningful_eq p (f.map x) i)

@[simp] theorem id_comp (f : Hom X Y) : (id Y).comp f = f := rfl
@[simp] theorem comp_id (f : Hom X Y) : f.comp (id X) = f := rfl

theorem assoc (h : Hom Y Z) (g : Hom X Y) (f : Hom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Restrict the profiles on objects and on arrows. -/
def restrict (f : Hom X Y) (r : Q → P) : Hom (X.restrict r) (Y.restrict r) :=
  ⟨f.map, fun q => f.layout_eq (r q), fun q => f.valid_iff (r q),
    fun q => f.meaningful_eq (r q)⟩

theorem restrict_id (r : Q → P) : (id X).restrict r = id (X.restrict r) := rfl

theorem restrict_comp (r : Q → P) (g : Hom Y Z) (f : Hom X Y) :
    (g.comp f).restrict r = (g.restrict r).comp (f.restrict r) := rfl

theorem map_id : (id X).map = _root_.id := rfl

theorem map_comp (g : Hom Y Z) (f : Hom X Y) :
    (g.comp f).map = g.map ∘ f.map := rfl

end Hom

/-- No value needs an image. Size zero with alignment one is valid geometry. -/
def initial (P : Type a) : Bundle.{u} P where
  El := PEmpty
  rep _ := ⟨.packed 0, {
    valid := PEmpty.elim
    mask := PEmpty.elim
    nonempty x := PEmpty.elim x
    size_eq {x} := PEmpty.elim x
    padding_irrel {x} := PEmpty.elim x }⟩

def fromInitial (X : Bundle P) : Hom (initial P) X :=
  ⟨PEmpty.elim, fun _ x => PEmpty.elim x, fun _ x => PEmpty.elim x, fun _ x => PEmpty.elim x⟩

theorem initial_unique (X : Bundle P) (f : Hom (initial P) X) : f = fromInitial X := by
  cases f with | mk m _ _ _ =>
    have h : m = PEmpty.elim := funext fun x => PEmpty.elim x
    cases h; rfl

theorem restrict_initial (r : Q → P) : (initial.{u} P).restrict r = initial Q := rfl

end Bundle

/-- Arrows observe both the chosen interpretation and every explicit ABI. -/
abbrev Chosen.Hom (X Y : Chosen P) := Bundle.Hom X.both Y.both

def Chosen.initial (p : P) : Chosen.{u} P := ⟨Bundle.initial P, p⟩

def Chosen.fromInitial (p : P) (X : Chosen P) : Chosen.Hom (Chosen.initial p) X :=
  Bundle.fromInitial X.both

theorem Chosen.initial_unique (p : P) (X : Chosen P) (f : Chosen.Hom (Chosen.initial p) X) :
    f = Chosen.fromInitial p X := Bundle.initial_unique X.both f

end Silmaril.TypeFamily
