module

public import Silmaril.Machine.SQLite.Handle.Defs

@[expose] public section

namespace Silmaril.Machine.SQLite.Handle.Focus

open GlobalState

universe u v w

/-- Store comonad with a shared environment. Positions need not be valid handles. -/
structure View (S I : Type u) (A : Type v) where
  world : S
  key : I
  peek : I → A

namespace View

variable {S I : Type u} {A : Type v} {B : Type w}

def seek (x : View S I A) (i : I) : View S I A := { x with key := i }

def extract (x : View S I A) : A := x.peek x.key

def map (f : A → B) (x : View S I A) : View S I B :=
  ⟨x.world, x.key, f ∘ x.peek⟩

def duplicate (x : View S I A) : View S I (View S I A) :=
  ⟨x.world, x.key, x.seek⟩

end View

variable {Id Owner : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Other : ObjectKind → Type u}

/-- Canonical view ties every observation to the retained history. -/
def observe (h : HistoryOf Id Owner Other) (i : Id) :
    View (HistoryOf Id Owner Other) Id (Option (HistoryEntry (Payload Id Owner Other))) :=
  ⟨h, i, h.lookup⟩

end Silmaril.Machine.SQLite.Handle.Focus
