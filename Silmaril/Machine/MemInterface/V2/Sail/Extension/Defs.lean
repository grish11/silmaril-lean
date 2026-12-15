module

public import Silmaril.Machine.MemInterface.V2.Sail.Control.Defs

/-!
# Adding typed requests to a Sail memory interface

The two handlers share one state. Either may inspect or change it. Memory
and API observations have disjoint tags. Restriction keeps the whole state
and the independent environment relation.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Extension

open CategoryTheory
open Control (Handler)

variable {I A : Interface.{0, 0}} {T E F S : Type}

/-- Add requests without changing the reply type of any request. -/
abbrev sum (I A : Interface.{0, 0}) : Interface.{0, 0} where
  Cmd := I.Cmd ⊕ A.Cmd
  Reply := Sum.elim I.Reply A.Reply

/-- Embed the original memory vocabulary. -/
def inl (I A : Interface.{0, 0}) : Interface.Hom I (sum I A) :=
  ⟨Sum.inl, fun _ r => r⟩

/-- Embed the extra API. -/
def inr (I A : Interface.{0, 0}) : Interface.Hom A (sum I A) :=
  ⟨Sum.inr, fun _ r => r⟩

/-- Answer a request with its own handler and tag the resulting event. -/
def handler (H : Handler I T E S) (K : Handler A T F S) :
    Handler (sum I A) T (E ⊕ F) S
  | t, .inl c, r, .inl e, s, s' => H t c r e s s'
  | t, .inr c, r, .inr f, s, s' => K t c r f s s'
  | _, _, _, _, _, _ => False

/-- The two relations consumed by `Control.Program.run`. Initial states
and completion tests are supplied by the caller. -/
structure Model (I : Interface.{0, 0}) (T E : Type) : Type 1 where
  State : Type
  handle : Handler I T E State
  env : State → State → Prop

/-- Forward simulation preserving the thread, request, reply and event.
Independent environment ticks must also be simulated. -/
structure Model.Hom (M N : Model I T E) where
  fn : M.State → N.State
  handles : ∀ {t c r e s s'}, M.handle t c r e s s' → N.handle t c r e (fn s) (fn s')
  steps : ∀ {s s'}, M.env s s' → N.env (fn s) (fn s')

instance : Category.{0} (Model I T E) where
  Hom := Model.Hom
  id _ := ⟨id, fun h => h, fun h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun h => g.handles (f.handles h), fun h => g.steps (f.steps h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A model with a second family of requests on the very same state. -/
structure Extended (I A : Interface.{0, 0}) (T E F : Type) : Type 1 where
  base : Model I T E
  extra : Handler A T F base.State

/-- Use the existing Sail scheduler with both request families. -/
def Extended.handle (X : Extended I A T E F) : Handler (sum I A) T (E ⊕ F) X.base.State :=
  handler X.base.handle X.extra

/-- The same state map must simulate both handlers. -/
structure Extended.Hom (X Y : Extended I A T E F) where
  base : X.base ⟶ Y.base
  extra : ∀ {t c r f s s'}, X.extra t c r f s s' → Y.extra t c r f (base.fn s) (base.fn s')

instance : Category.{0} (Extended I A T E F) where
  Hom := Extended.Hom
  id X := ⟨𝟙 X.base, fun h => h⟩
  comp f g := ⟨f.base ≫ g.base, fun h => g.extra (f.extra h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Forget the API vocabulary and its simulation obligation. No state,
environment step or memory response is discarded. -/
def forget (I A : Interface.{0, 0}) (T E F : Type) :
    Extended I A T E F ⥤ Model I T E where
  obj X := X.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical section. All new requests are disabled. -/
def disabled (I A : Interface.{0, 0}) (T E F : Type) :
    Model I T E ⥤ Extended I A T E F where
  obj M := ⟨M, fun _ _ _ _ _ _ => False⟩
  map f := ⟨f, fun h => h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Machine.MemInterface.V2.Sail.Extension
