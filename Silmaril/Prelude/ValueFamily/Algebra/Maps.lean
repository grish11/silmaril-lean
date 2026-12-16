module

public import Silmaril.Prelude.ValueFamily.Algebra.Defs

/-! The tag always moves forward. The fibre arrow chooses the variance. -/

@[expose] public section
namespace Silmaril.ValueFamily

inductive Direction where
  | push
  | pull

namespace Direction

abbrev Fiber : Direction → Type → Type → Type
  | .push, A, B => A → B
  | .pull, A, B => B → A

def identity {A : Type} : (d : Direction) → d.Fiber A A
  | .push | .pull => id

def compose {A B C : Type} : (d : Direction) → d.Fiber B C → d.Fiber A B → d.Fiber A C
  | .push, g, f => g ∘ f
  | .pull, g, f => f ∘ g

end Direction

/-- One target tag and one fibre arrow per source tag. Neither order nor names are required. -/
structure Map (d : Direction) (F G : Type) [Family.{0,0,0} F] [Family.{0,0,0} G] where
  run : (s : Tag F) → (t : Tag G) × d.Fiber (El F s) (El G t)

abbrev Push := Map .push
abbrev Pull := Map .pull

variable {d : Direction} {F G H K : Type}
variable [Family.{0,0,0} F] [Family.{0,0,0} G] [Family.{0,0,0} H] [Family.{0,0,0} K]

namespace Map

abbrev tag (f : Map d F G) (s : Tag F) := (f.run s).1
abbrev fiber (f : Map d F G) (s : Tag F) := (f.run s).2

def of (r : Tag F → Tag G) (a : (s : Tag F) → d.Fiber (El F s) (El G (r s))) : Map d F G :=
  ⟨fun s => ⟨r s, a s⟩⟩

def id (d : Direction) (F : Type) [Family.{0,0,0} F] : Map d F F :=
  ⟨fun s => ⟨s, d.identity⟩⟩

def comp (g : Map d G H) (f : Map d F G) : Map d F H :=
  ⟨fun s => ⟨g.tag (f.tag s), d.compose (g.fiber (f.tag s)) (f.fiber s)⟩⟩

theorem ext {f g : Map d F G} (h : ∀ s, f.run s = g.run s) : f = g :=
  congrArg Map.mk (funext h)

@[simp] theorem id_comp (f : Map d F G) : (id d G).comp f = f := by cases d <;> rfl
@[simp] theorem comp_id (f : Map d F G) : f.comp (id d F) = f := by cases d <;> rfl

theorem assoc (h : Map d H K) (g : Map d G H) (f : Map d F G) :
    (h.comp g).comp f = h.comp (g.comp f) := by cases d <;> rfl

/-- Act componentwise on disjoint tags. -/
def pair (f : Map d F G) (g : Map d H K) : Map d (Pair F H) (Pair G K) where
  run
    | .inl s => ⟨.inl (f.tag s), f.fiber s⟩
    | .inr t => ⟨.inr (g.tag t), g.fiber t⟩

end Map

def push (f : Push F G) (x : Payload F) : Payload G := ⟨f.tag x.1, f.fiber x.1 x.2⟩

def pull (f : Pull F G) (x : Tuple G) : Tuple F := fun t => f.fiber t (x (f.tag t))

@[simp] theorem push_id (x : Payload F) : push (Map.id .push F) x = x := rfl
@[simp] theorem pull_id (x : Tuple F) : pull (Map.id .pull F) x = x := rfl

theorem push_comp (f : Push F G) (g : Push G H) :
    push (g.comp f) = push g ∘ push f := rfl

theorem pull_comp (f : Pull F G) (g : Pull G H) :
    pull (g.comp f) = pull f ∘ pull g := rfl

theorem pull_pair (f : Pull F G) (g : Pull H K) (x : Tuple (Pair G K)) :
    Pair.split (pull (f.pair g) x) = (pull f (Pair.split x).1, pull g (Pair.split x).2) := rfl

variable {T U V : Type}

/-- Move the active payload forward. The destination injections may overlap. -/
def Push.lift [GetTag T F] [Variant T F] [Union U G] (f : Push F G) (x : T) : U :=
  pack G (push f (unpack F x))

/-- Read the selected fields and assemble the source tuple. -/
def Pull.lift [Intersection U G] [Intersection T F] [Product T F] (f : Pull F G) (x : U) : T :=
  Product.assemble (F := F) (pull f (fields G x))

theorem Push.lift_id [Union T F] [GetTag T F] [Variant T F] [Coproduct T F] (x : T) :
    Push.lift (Map.id .push F) x = x := Coproduct.inject_unpack (F := F) x

theorem Pull.lift_id [Intersection T F] [Product T F] (x : T) :
    Pull.lift (Map.id .pull F) x = x := Product.assemble_project (F := F) x

theorem Push.lift_comp [GetTag T F] [Variant T F]
    [Union U G] [GetTag U G] [Variant U G] [Coproduct U G] [Union V H]
    (f : Push F G) (g : Push G H) (x : T) :
    (Push.lift (g.comp f) x : V) = g.lift (f.lift x : U) := by
  unfold Push.lift pack
  rw [Coproduct.unpack_inject]; rfl

theorem Pull.lift_comp [Intersection V H] [Intersection U G] [Product U G]
    [Intersection T F] [Product T F] (f : Pull F G) (g : Pull G H) (x : V) :
    (Pull.lift (g.comp f) x : T) = f.lift (g.lift x : U) := by
  have h (y : Tuple G) : fields G (Product.assemble (F := G) y : U) = y :=
    funext (Product.project_assemble (T := U) (F := G) y)
  unfold Pull.lift; rw [h]; rfl

end Silmaril.ValueFamily
