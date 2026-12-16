module

public import Silmaril.SSA.SeparationInstitution.Presentation.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Contracts over Neel Krishnaswami's separation algebras

A linked signature gives interpretations to names in a fixed native vocabulary.
Models vary over inputs. A program name in the native vocabulary can itself
be an intrinsically typed term, including its annotations and binders.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Native

open CategoryTheory Silmaril.Logic.Institution
open _root_.SSA (SepAlg)

/-- Forget cancellation and, where present, the nominal structure. The
carrier, unit and compatibility relation remain definitionally unchanged. -/
def resource (W : Type) [SepAlg W] : Logic.Separation.Resource where
  carrier := W
  unit := SepAlg.emp
  join := SepAlg.Join
  functional := SepAlg.join_func
  unit_join a _ := ⟨fun h => SepAlg.join_func (SepAlg.join_comm (SepAlg.join_emp a)) h,
    fun e => e ▸ SepAlg.join_comm (SepAlg.join_emp a)⟩
  comm _ _ _ := ⟨SepAlg.join_comm, SepAlg.join_comm⟩
  assoc _ _ _ _ := ⟨fun ⟨_, h, k⟩ => SepAlg.join_assoc h k,
    fun ⟨_, h, k⟩ => SepAlg.join_assoc' k h⟩

variable {G W X N : Type}

abbrev vocabulary (X : Type) : Vocabulary := ⟨Empty, X, Empty, Empty⟩

/-- Predicate names may depend on the input. All native code is available
by name. There are no additional instructions or shared-state parameters. -/
abbrev signature (G W X N : Type) : Signature (vocabulary X) :=
  ⟨⟨G → Set W⟩, N⟩

/-- A local, input-indexed judgment. Its code type and exit sort are fixed. -/
abbrev Meaning (G W X N : Type) := G → N → Set W → (X → Set W) → Prop

def semantics [SepAlg W] (J : Meaning G W X N) : Semantics (vocabulary X) where
  World := ULift G
  resource _ := resource W
  Code _ := ULift N
  const _ k := k.elim
  app _ b := b.elim
  valid g t _ := J g.down t.down

def model [SepAlg W] (J : Meaning G W X N) (g : G) :
    Model (semantics J) (signature G W X N) :=
  ⟨⟨g⟩, fun p => p g, ULift.up⟩

/-- A link is a signature translation into the interpreted vocabulary.
Morphisms are precisely the commuting triangles in the slice category. -/
abbrev Link (G W X N : Type) := Over (signature G W X N)

def room [SepAlg W] (J : Meaning G W X N) (A : Link G W X N) : Room :=
  ⟨Sentence A.left, Cat.of (Discrete G),
    fun g p => p.Satisfies (reduct A.hom (model J g.as))⟩

def native (G W X N : Type) : Link G W X N := Over.mk (𝟙 _)

/-- Supply a program translation, retaining the input predicates. -/
def translate {M : Type} (f : M → N) : signature G W X M ⟶ signature G W X N :=
  ⟨id, fun t => .name (f t)⟩

def contract (p : G → Set W) (t : N) (q : G → X → Set W) :
    Sentence (signature G W X N) :=
  .triple Empty.elim (.atom p) (.name t) (fun x => .atom (fun g => q g x))

/-- Use the logic's separating conjunction around the pre- and postcondition. -/
def framed (p : G → Set W) (t : N) (q : G → X → Set W) (f : G → Set W) :
    Sentence (signature G W X N) :=
  .triple Empty.elim (.sep (.atom p) (.atom f)) (.name t)
    (fun x => .sep (.atom (fun g => q g x)) (.atom f))

/-- Institutional validity at the identity link. -/
def Valid [SepAlg W] (J : Meaning G W X N) (s : Sentence (signature G W X N)) : Prop :=
  (room J (native G W X N)).Entails ∅ s

/-- The source uses sets of result/resource pairs. -/
def post (q : X → Set W) : Set (X × W) := {y | y.2 ∈ q y.1}

def fiber (Q : Set (X × W)) (x : X) : Set W := {w | (x, w) ∈ Q}

end Silmaril.SSA.SeparationInstitution.Native
