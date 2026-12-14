module

public import Silmaril.Semantics.BrookesRA.Closure.Thms
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Rat.Encodable

/-! The §7.2 carrier. Countable support on return values allows arbitrary
higher-order result types. For the paper alphabets it is equivalent to
countability of the entire trace set. -/

@[expose] public section

namespace Silmaril.Semantics.BrookesRA

variable {L V X : Type}

def results (P : Frame L V → X → Prop) : Set X := {x | ∃ t, P t x}

def traces (P : Frame L V → X → Prop) : Set (Frame L V × X) := {p | P p.1 p.2}

structure Behavior (L V : Type) (M : Model) (X : Type) where
  accepts : Frame L V → X → Prop
  valid : ∀ {t x}, accepts t x → Valid t
  stable : ∀ {s t x}, accepts s x → rewrite M s t → Valid t → accepts t x
  small : (results accepts).Countable

def saturate (M : Model) (P : Frame L V → X → Prop) (t : Frame L V) (x : X) : Prop :=
  Close M (fun s => P s x) t

end Silmaril.Semantics.BrookesRA
