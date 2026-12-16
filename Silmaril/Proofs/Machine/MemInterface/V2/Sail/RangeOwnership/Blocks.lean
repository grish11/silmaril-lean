module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Control

/-! Build protocol schedules from visible source turns. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Rights Scheduled)
open InfiniteScheduler (RawState Tick raw)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {x y : RawState X} {z : Tick}
  {o r : Rights} {m : Mem} {es : List (Action Nat)}

open MixedScheduler (Issue Ready Transfer)

private theorem turn {q q' : Site X} {a : Action Nat} {v : Mem} (st : Issue root q a q')
    (inv : At root q m o) (mem : Protocol.step m a v) :
    ∃ r, Transfer o a r ∧ At root q' v r := by
  cases a with
  | mem e =>
    cases st with
    | mem node =>
      obtain ⟨heap, g, D, s, eq, inv, acc⟩ := inv
      exact ⟨o, offer inv acc node, data_at inv eq acc node mem⟩
  | sync =>
    change v = m at mem
    subst v
    obtain ⟨r, next, tr⟩ := sync_at inv st
    exact ⟨r, tr, next⟩

theorem block_permissions {q q' : Site X} {v : Mem} (inv : At root q m o)
    (pool : Execution (Issue root) q es q') (sc : Execution Protocol.step m es v) :
    ∃ r, Execution Transfer o es r ∧ At root q' v r := by
  induction pool generalizing o m with
  | nil => cases sc; exact ⟨o, .nil _, inv⟩
  | cons st _ ih =>
    cases sc with
    | cons go more =>
      obtain ⟨r, tr, next⟩ := turn st inv go
      obtain ⟨n, rest, cut⟩ := ih next more
      exact ⟨n, .cons tr rest, cut⟩

private theorem erase {p q : MixedScheduler.State X} {zs : List Tick}
    (h : (Protocol.schedule (MixedScheduler.program root)).MTr p zs q) :
    (Protocol.schedule (raw root)).MTr (p.1.1, p.2) zs (q.1.1, q.2) := by
  induction h with
  | refl => exact .refl
  | @stepL p z q _ _ go _ ih =>
    exact .stepL (forget (x := (p.1.1, p.2)) (y := (q.1.1, q.2)) (o := p.1.2) (r := q.1.2) go) ih

theorem realize {v : Mem} (inv : At root x.1 m o) (pool : Execution (Issue root) x.1 es y.1)
    (ready : Execution Ready x.2 es y.2) (sc : Execution Protocol.step m es v) :
    Visible.Runs (Protocol.schedule (raw root)) x es y ∧
    ∃ r, At root y.1 v r ∧ ∀ b p, MixedScheduler.Checked b p root (label x o) (label y r) m es v := by
  obtain ⟨r, tr, hit⟩ := block_permissions inv pool sc
  have run : Scheduled root (label x o) es (label y r) := by
    rw [← List.append_nil es]
    exact MixedScheduler.realize pool tr ready ⟨[], .refl, rfl⟩
  refine ⟨?_, r, hit, fun _ _ => MixedScheduler.checked_iff.mpr ⟨run, sc⟩⟩
  obtain ⟨zs, h, eq⟩ := run
  exact ⟨zs, erase h, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
