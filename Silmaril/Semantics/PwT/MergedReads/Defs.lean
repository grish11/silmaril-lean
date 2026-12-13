module

public import Silmaril.Semantics.PwT.SelectedCopy.Defs

/-! # Two reads of one location in the Coq rules (§9.1) -/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- One occurrence per operand, counted by name. The lists can repeat
a name and the two operands can share it. Guards and preconditions are
otherwise arbitrary. S2 requires the labels to agree on overlap. -/
structure TwoReads (α : ThreadId) (r s : Reg) (x : Loc) (d f : Event) (L : Model) where
  first : Model
  second : Model
  u : Event → Value
  v : Event → Value
  g : Event → Formula
  h : Event → Formula
  firstRead : Read first α r .relaxed x u g
  secondRead : Read second α s .relaxed x v h
  left : ∀ e, e ∈ first.events ↔ e = d
  right : ∀ e, e ∈ second.events ↔ e = f
  seq : Seq L first second

end Silmaril.Semantics.PwT
