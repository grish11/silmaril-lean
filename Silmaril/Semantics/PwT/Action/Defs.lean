module

/-!
# Events and actions for Pomsets with Transformers

Adapted from weakmemory/pwt (`Events.v`, `Action.v`) and IMM 1.4
(`basic/Events.v`). See `NOTICES/PwT` for both MIT notices.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

abbrev Event := Nat
abbrev Value := Nat
/-- Coq's binary positive identifiers, represented by their numeric values. -/
abbrev Ident := {n : Nat // 0 < n}
abbrev Reg := Ident
abbrev Loc := Ident
abbrev ThreadId := Ident

def initThread : ThreadId := ⟨1, by decide⟩

def Event.fresh (es : List Event) : Event := 1 + es.foldr max 0

inductive Mode where
  | plain | relaxed | acquire | release | acqRel | sc
  deriving DecidableEq, Repr

/-- IMM's partial order. Acquire and release are incomparable. -/
def Mode.le : Mode → Mode → Bool
  | .plain, _ => true
  | _, .plain => false
  | .relaxed, _ => true
  | .acquire, .acquire | .acquire, .acqRel
  | .release, .release | .release, .acqRel
  | .acqRel, .acqRel | _, .sc => true
  | _, _ => false

inductive XMode where
  | plain | acquire
  deriving DecidableEq, Repr

inductive Label where
  | load (exclusive : Bool) (mode : Mode) (loc : Loc) (val : Value)
  | store (strength : XMode) (mode : Mode) (loc : Loc) (val : Value)
  | fence (mode : Mode)
  deriving DecidableEq, Repr

structure Action where
  label : Label
  thread : ThreadId
  deriving DecidableEq, Repr

namespace Action

def defaultAction : Action := ⟨.fence .plain, initThread⟩

def mode (a : Action) : Mode :=
  match a.label with
  | .load _ m .. | .store _ m .. | .fence m => m

def loc (a : Action) : Option Loc :=
  match a.label with
  | .load _ _ x _ | .store _ _ x _ => some x
  | .fence _ => none

def val (a : Action) : Option Value :=
  match a.label with
  | .load _ _ _ v | .store _ _ _ v => some v
  | .fence _ => none

def isRead (a : Action) : Bool := a.label matches .load ..
def isWrite (a : Action) : Bool := a.label matches .store ..
def isFence (a : Action) : Bool := a.label matches .fence ..
def isSC (a : Action) : Bool := a.mode == .sc

/-- Both `is_mode_le` and `is_mode_ge` in Action.v test this direction. -/
def atLeast (a : Action) (m : Mode) : Bool := m.le a.mode

def isRelease (a : Action) : Bool :=
  (a.isWrite && a.atLeast .acqRel) || (a.isFence && a.atLeast .release)

/-- IMM compares optional locations, so two fences overlap. -/
def overlaps (a b : Action) : Bool := a.loc == b.loc

def blocks (a b : Action) : Bool := a.isWrite && b.isRead && a.overlaps b

def matchesRead (a b : Action) : Bool := a.blocks b && a.val == b.val

def cohDelays (a b : Action) : Bool :=
  (a.overlaps b &&
    ((a.isWrite && b.isWrite) || (a.isRead && b.isWrite) || (a.isWrite && b.isRead))) ||
  (a.isSC && b.isSC)

def syncDelays (a b : Action) : Bool :=
  b.isRelease ||
  (a.isRead && b.isFence && b.atLeast .acquire) ||
  (a.isRead && a.atLeast .acqRel) ||
  (a.isFence && a.atLeast .acquire) ||
  (a.isFence && a.atLeast .release && b.isWrite) ||
  (a.overlaps b && a.isWrite && a.atLeast .acqRel && b.isWrite)

end Action
end Silmaril.Semantics.PwT
