module

public import Silmaril.Semantics.PwT.Fulfillment.Composition.Defs

/-! # MCA2 local order on named operand splits

The Leaky Semicolon, artifact draft, Defs. 4.1 and 5.2. These are
additional order clauses, separate from Common, C7, exact RF restriction
and the underlying statement judgment.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT.Fulfillment.MCA2

/-- Ordinary fixed-location actions with modes from §4.1. -/
def ordinary (a : Action) : Bool :=
  match a.label with
  | .load false m .. => m == .relaxed || m == .acquire || m == .sc
  | .store .plain m .. => m == .relaxed || m == .release || m == .sc
  | .fence m => m == .acquire || m == .release || m == .sc
  | _ => false

/-- Def. 4.1, interpreted on the ordinary actions above. In particular,
release and acquire include SC. The SC conflict pairs are accesses. -/
def delays (a b : Action) : Bool :=
  let rel := fun m : Mode => m == .release || m == .sc
  let acq := fun m : Mode => m == .acquire || m == .sc
  let ww := a.isWrite && b.isWrite && a.overlaps b
  let co := a.blocks b || b.blocks a || ww
  let sync := ((b.isWrite || b.isFence) && rel b.mode) ||
    (a.isRead && b.isFence && acq b.mode) ||
    ((a.isRead || a.isFence) && acq a.mode) ||
    (a.isFence && rel a.mode && b.isWrite) ||
    (ww && rel a.mode)
  let sc := a.isSC && b.isSC && !a.isFence && !b.isFence
  co || sync || sc

/-- P6a and P6b. The operands determine the split, independently of tags. -/
structure ParallelOrder (P A B : Model) (rf : RF) : Prop where
  forward : ∀ d ∈ A.events, ∀ e ∈ B.events, rf d e → P.dep d e
  backward : ∀ d ∈ A.events, ∀ e ∈ B.events, rf e d → P.dep e d

/-- Unconditional delay bound printed I6a in Def. 5.1. Its use on a
sequential split follows the accompanying prose. -/
def DelayOrder (P A B : Model) : Prop :=
  ∀ d ∈ A.events, ∀ e ∈ B.events,
    delays (A.label d) (B.label e) = true → d = e ∨ P.dep d e

/-- S6a permits the exact forward RF edge in lieu of the delay bound. -/
def S6a (P A B : Model) (rf : RF) : Prop :=
  ∀ d ∈ A.events, ∀ e ∈ B.events,
    delays (A.label d) (B.label e) = true → rf d e ∨ d = e ∨ P.dep d e

/-- S6b quantifies over every source of the right read in the parent. -/
def S6b (P A B : Model) (rf : RF) : Prop :=
  ∀ d ∈ A.events, ∀ e ∈ B.events, (A.label d).blocks (B.label e) = true →
    ∀ c, rf c e → d = c ∨ P.dep d c

def SequenceOrder (P A B : Model) (rf : RF) : Prop :=
  S6a P A B rf ∧ S6b P A B rf

end Silmaril.Semantics.PwT.Fulfillment.MCA2
