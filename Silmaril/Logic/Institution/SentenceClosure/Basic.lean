module

public import Silmaril.Logic.Fragments.Institution.Thms
public import Silmaril.Logic.Institution.Morphism

/-!
# Interpreted syntax over the sentences of an institution

Use `ofFragment` and `ofTranslation` for the existing size-preserving API.
The two universe levels of `Syntax` allow a form to contain, for example, an
index type larger than its atoms. Neither level constrains the model category.

A comparison changes only sentences. It therefore reflects as well as
preserves entailment, even if it identifies distinct sentences. Lifting an
arbitrary base comorphism retains its model map, so reflection there still
requires a hypothesis such as model expansion.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure

open CategoryTheory
universe w z t u v u' v' m₁ m₂ i

/-- The laws of `Fragments.Fragment` with independent input and output levels. -/
structure Syntax where
  Form : Type w → Type z
  map : {A B : Type w} → (A → B) → Form A → Form B
  eval : {A : Type w} → (A → Prop) → Form A → Prop
  map_id : ∀ {A} (p : Form A), map id p = p
  map_comp : ∀ {A B C} (f : A → B) (g : B → C) (p : Form A),
    map (g ∘ f) p = map g (map f p)
  satisfaction : ∀ {A B} (f : A → B) (V : B → Prop) (p : Form A),
    eval V (map f p) ↔ eval (V ∘ f) p

/-- Use an existing fragment and its laws without changing the formula type. -/
def ofFragment (F : Fragments.Fragment.{w}) : Syntax.{w,w} :=
  ⟨F.Form, F.map, F.eval, F.map_id, F.map_comp, F.satisfaction⟩

namespace Syntax

variable (F : Syntax.{w,z})

/-- The underlying functor on types forgets evaluation. -/
def types : Type w ⥤ Type z where
  obj := F.Form
  map f := TypeCat.ofHom (F.map f)
  map_id _ := by ext p; exact F.map_id p
  map_comp f g := by ext p; exact F.map_comp f g p

/-- First form inner sentences with `F`, then outer sentences with `G`. -/
def comp (G : Syntax.{z,t}) : Syntax.{w,t} where
  Form A := G.Form (F.Form A)
  map f := G.map (F.map f)
  eval V := G.eval (F.eval V)
  map_id p := by rw [show F.map id = id from funext F.map_id, G.map_id]
  map_comp f g p := by
    rw [show F.map (g ∘ f) = F.map g ∘ F.map f from funext (F.map_comp f g), G.map_comp]
  satisfaction f V p := by
    rw [G.satisfaction, show F.eval V ∘ F.map f = F.eval (V ∘ f) from
      funext fun a => propext (F.satisfaction f V a)]

/-- Interpret forms at the valuation given by each base model. -/
abbrev room (R : Room.{w,m₁,m₂}) : Room.{z,m₁,m₂} :=
  ⟨F.Form R.Sen, R.Mod, fun M => F.eval (R.Sat M)⟩

/-- Rename atoms and keep the entire model reduct functor. -/
def corridor {R S : Room.{w,m₁,m₂}} (c : R ⟶ S) : F.room R ⟶ F.room S :=
  ⟨F.map c.sen, c.mod, fun M p => by
    change F.eval (S.Sat M) (F.map c.sen p) ↔ F.eval (R.Sat (c.mod.obj M)) p
    rw [F.satisfaction, show S.Sat M ∘ c.sen = R.Sat (c.mod.obj M) from
      funext fun a => propext (c.sat M a)]⟩

def rooms : Room.{w,m₁,m₂} ⥤ Room.{z,m₁,m₂} where
  obj := F.room
  map := F.corridor
  map_id _ := Room.hom_ext (funext F.map_id) rfl
  map_comp c d := Room.hom_ext (funext (F.map_comp c.sen d.sen)) rfl

/-- Postcomposition leaves the signature category unchanged. -/
def inst (A : Inst.{u,v,w,m₁,m₂}) : Inst.{u,v,z,m₁,m₂} :=
  ⟨A.Sign, A.I ⋙ F.rooms⟩

theorem sentenceFunctor_inst (A : Inst.{u,v,w,m₁,m₂}) :
    sentenceFunctor (F.inst A).I = sentenceFunctor A.I ⋙ F.types := rfl

theorem modelFunctor_inst (A : Inst.{u,v,w,m₁,m₂}) :
    modelFunctor (F.inst A).I = modelFunctor A.I := rfl

theorem sat_inst (A : Inst.{u,v,w,m₁,m₂}) (S : A.Sign) (M : (A.I.obj S).Mod)
    (p : F.Form (A.I.obj S).Sen) :
    ((F.inst A).I.obj S).Sat M p ↔ F.eval ((A.I.obj S).Sat M) p := Iff.rfl

/-- Act on an existing comorphism by whiskering its room transformation. -/
def coHom {A : Inst.{u,v,w,m₁,m₂}} {B : Inst.{u',v',w,m₁,m₂}} (f : Inst.CoHom A B) :
    Inst.CoHom (F.inst A) (F.inst B) :=
  ⟨f.Φ, Functor.whiskerRight f.ρ F.rooms⟩

theorem coHom_app {A : Inst.{u,v,w,m₁,m₂}} {B : Inst.{u',v',w,m₁,m₂}}
    (f : Inst.CoHom A B) (S : A.Sign) :
    ((F.coHom f).ρ.app S) = F.corridor (f.ρ.app S) := rfl

end Syntax

/-- On the original universes the two room functors agree definitionally. -/
theorem ofFragment_rooms (F : Fragments.Fragment.{w}) :
    (ofFragment F).rooms = F.rooms := rfl

/-- A natural translation can compare different output universes. -/
structure Comparison (F : Syntax.{w,z}) (G : Syntax.{w,t}) where
  translate : {A : Type w} → F.Form A → G.Form A
  natural : ∀ {A B} (f : A → B) (p : F.Form A),
    translate (F.map f p) = G.map f (translate p)
  satisfaction : ∀ {A} (V : A → Prop) (p : F.Form A),
    G.eval V (translate p) ↔ F.eval V p

def ofTranslation {F G : Fragments.Fragment.{w}} (c : Fragments.Translation F G) :
    Comparison (ofFragment F) (ofFragment G) :=
  ⟨c.translate, c.natural, c.satisfaction⟩

namespace Comparison

variable {F : Syntax.{w,z}} {G : Syntax.{w,t}} (c : Comparison F G)

theorem sat_iff (R : Room.{w,m₁,m₂}) (M : R.Mod) (p : F.Form R.Sen) :
    (G.room R).Sat M (c.translate p) ↔ (F.room R).Sat M p :=
  c.satisfaction (R.Sat M) p

/-- Direct image of arbitrary premises, including the empty set. -/
theorem entails_iff (R : Room.{w,m₁,m₂}) (Γ : Set (F.Form R.Sen)) (p : F.Form R.Sen) :
    (F.room R).Entails Γ p ↔ (G.room R).Entails (c.translate '' Γ) (c.translate p) := by
  simp only [Room.Entails, Syntax.room, Set.forall_mem_image, c.satisfaction]

/-- Corridors and bundled comorphisms require equal output universes. -/
def rooms {H : Syntax.{w,z}} (d : Comparison F H) :
    (F.rooms : Room.{w,m₁,m₂} ⥤ _) ⟶ H.rooms where
  app R := ⟨d.translate, 𝟭 R.Mod, d.sat_iff R⟩
  naturality _ _ f := Room.hom_ext (funext (d.natural f.sen)) rfl

def coHom {H : Syntax.{w,z}} (d : Comparison F H) (A : Inst.{u,v,w,m₁,m₂}) :
    Inst.CoHom (F.inst A) (H.inst A) :=
  ⟨𝟭 A.Sign, Functor.whiskerLeft A.I d.rooms⟩

end Comparison

/-! ## Represented meets and joins

These results apply to *any* room, including the original one. A family
can be empty or have repeated members. Existence of a representing sentence
is a separate premise. The order is local to the room.
-/

variable (R : Room.{w,m₁,m₂})

/-- Pull back pointwise implication along the truth predicate. -/
@[instance_reducible] def sentencePreorder : Preorder R.Sen :=
  Preorder.lift (fun p M => R.Sat M p)

theorem le_iff_entails (p q : R.Sen) :
    (sentencePreorder R).le p q ↔ R.Entails {p} q := by
  change (∀ M, R.Sat M p → R.Sat M q) ↔ _
  simp only [Room.Entails, Set.mem_singleton_iff, forall_eq]

theorem le_meet_iff {ι : Type i} (p : ι → R.Sen) (a : R.Sen)
    (h : ∀ M, R.Sat M a ↔ ∀ j, R.Sat M (p j)) (b : R.Sen) :
    (sentencePreorder R).le b a ↔ ∀ j, (sentencePreorder R).le b (p j) :=
  ⟨fun k j M hb => (h M).mp (k M hb) j, fun k M hb => (h M).mpr (fun j => k j M hb)⟩

theorem join_le_iff {ι : Type i} (p : ι → R.Sen) (a : R.Sen)
    (h : ∀ M, R.Sat M a ↔ ∃ j, R.Sat M (p j)) (b : R.Sen) :
    (sentencePreorder R).le a b ↔ ∀ j, (sentencePreorder R).le (p j) b :=
  ⟨fun k j M hj => k M ((h M).mpr ⟨j, hj⟩),
    fun k M ha => ((h M).mp ha).elim (fun j hj => k j M hj)⟩

end Silmaril.Logic.Institution.SentenceClosure
