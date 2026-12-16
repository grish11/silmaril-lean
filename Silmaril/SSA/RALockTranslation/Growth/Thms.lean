module

public import Silmaril.SSA.RALockTranslation.Growth.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Growth

/-! Message preservation in Neel Krishnaswami's named machine. Extends
Silmaril's RARawTriples.history_reaches from keys to messages and registered
transfers. See NOTICES/KrishnaswamiSSA and parallel §§9.4(d,e). -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine SeparationComparison.History

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {x : A} {H J K : Hist A (Val A)}
  {c d : Tree (raLockSig A (Val A) El).R X} {w z : WStore A (Val A) × Free L}

/-- Every finite prefix in the original global machine retains all old
messages. Only registered transfers and ordinary RA steps are admitted. -/
theorem history_prefix (hr : (lockMachine g.locks).Reaches c w d z)
    (ha : Acts (Registered g) c) {F : Finset L} (hf : w.2 = Free.some F)
    (hx : w.1.val.val x = some (.hist H)) :
    ∃ J, z.1.val.val x = some (.hist J) ∧ Grows x H J :=
  Proofs.history_prefix hr ha hf hx

/-- The same guarantee along every interleaving, including all scheduler choices. -/
theorem scheduled_prefix {Y : Type} [Nominal A Y]
    {a : Tree (raLockSig A (Val A) El).R Y} {r : Tree (raLockSig A (Val A) El).R (X × Y)}
    {p : WStore A (Val A)} {F : Finset L} (hc : Acts (Registered g) c) (hd : Acts (Registered g) a)
    (h : (lockMachine g.locks).Reaches (g.sched.inter c a) (p, Free.some F) r z)
    (hx : p.val.val x = some (.hist H)) : ∃ J, z.1.val.val x = some (.hist J) ∧ Grows x H J :=
  Proofs.scheduled_prefix hc hd h hx

omit [DecidableEq A] [Infinite A] in
/-- For the shared-history message protocol it is necessary and sufficient to
check the old invariant and the payloads inserted in previously vacant slots. -/
theorem messages_iff {P : Val A → Prop} (h : Grows x H J) :
    Messages x P J ↔ Messages x P H ∧
      (∀ t v U, H.msg t = none → J.msg t = some (v, U) → P v) :=
  Proofs.messages_iff h

end SSA.RALockTranslation
