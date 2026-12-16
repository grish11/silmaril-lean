module

public import Silmaril.SSA.RALockTranslation.Visible.Thms

/-! Message preservation in Neel Krishnaswami's named machine. Extends
Silmaril's RARawTriples.history_reaches from keys to messages and registered
transfers. See NOTICES/KrishnaswamiSSA and parallel §§9.4(d,e). -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine SeparationComparison.History

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {x : A} {H J K : Hist A (Val A)}
  {c d : Tree (raLockSig A (Val A) El).R X} {w z : WStore A (Val A) × Free L}

/-- Old messages survive with their timestamps and published views.
Every new message publishes its own timestamp at this location.
A stale writer may insert into a hole before the last message. -/
def Grows (x : A) (H J : Hist A (Val A)) : Prop :=
  (∀ t, H.msg t ≠ none → J.msg t = H.msg t) ∧
  (∀ t v U, H.msg t = none → J.msg t = some (v, U) → U.ts x = t)

end SSA.RALockTranslation
