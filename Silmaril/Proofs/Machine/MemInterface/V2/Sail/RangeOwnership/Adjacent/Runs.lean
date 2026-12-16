module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Schedule
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Protocol

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

open Silmaril.X86.MemoryModel.Tso RaceUB
open InfiniteScheduler (raw)
open MixedScheduler (site)

theorem separated (a : Nat) (p : Policy) :
    ¬ HB (.store (a + 2) a [1]) [] (.store 0 (a + 1) [2]) ∧
    conflicts p (.store (a + 2) a [1]) (.store 0 (a + 1) [2]) = false := by
  constructor
  · intro hb
    have eq : a + 2 = 0 := (hb_mem _ _ []).mp hb
    omega
  · simp [conflicts, span]

theorem read_ordered (a : Nat) (first : Bool) :
    HB (.store (a + 2) a [1])
      ((if first then [.mem (.store 0 (a + 1) [2])] else []) ++
        [.sync (a + 2) .finish, .sync 0 (.join (a + 2))]) (.load 0 a [1]) := by
  have join : Pass (.thread (a + 2)) (.sync 0 (.join (a + 2))) (.thread 0) :=
    .inr ⟨_, _, rfl, rfl⟩
  cases first
  · exact .cons (.inl rfl) (.cons join (.nil _))
  · exact .cons (.inl rfl) (.cons (.inl rfl) (.cons join (.nil _)))

theorem runs (a : Nat) (first : Bool) (fits : a + 1 < 2 ^ 64) :
    ∃ y o r, At 0 (initial a).1 (bytes a) o ∧ y.1.pool.Done (Val.num 1) ∧
      y.2.status (a + 2) = .joined ∧ Visible.Runs (Protocol.schedule (raw 0)) (initial a) (word a first) y ∧
      ∀ b p, MixedScheduler.Checked b p 0 (label (initial a) o) (label y r) (bytes a) (word a first) (result a) := by
  obtain ⟨q, pool, done⟩ := issues a first
  obtain ⟨w, prot, joined⟩ := ready a first fits
  obtain ⟨o, inv⟩ := of_certified (certified a) (agrees a)
  obtain ⟨ctl, r, _, run⟩ := realize (x := initial a) (y := (q, w)) inv pool prot (memory a first)
  exact ⟨(q, w), o, r, inv, done, joined, ctl, run⟩

theorem exits (a : Nat) (first : Bool) (fits : a + 1 < 2 ^ 64) :
    ∃ B d, MixedScheduler.Path 0 (source a) (word a first) B d ∧
      SchedulerRA.agrees (result a) d.mem.heap ∧ RAModelBridge.Exits 0 (source a) B (.num 1) d ∧
      (model Nat).Mt.withSched.Exits (SSA.run (source a).pool) (heap a) B (.num 1) d.mem.heap := by
  obtain ⟨y, o, r, _, done, _, _, checked⟩ := runs a first fits
  have sc := MixedScheduler.checked_iff.mp (checked .sc .conflict)
  have live : MixedScheduler.Mapped (heap a) (word a first) := by
    cases first <;> simp [MixedScheduler.Mapped, word, SchedulerRA.mapped, heap]
  obtain ⟨B, d, path, _, _, eq, obs⟩ := MixedScheduler.runs (c := source a) sc rfl
    (certified a).1 (Finset.subset_insert ..) (agrees a) (.inl live)
  have same : d.pool = y.1.pool := congrArg MixedScheduler.Site.pool eq
  exact ⟨B, d, path, obs, MixedScheduler.exit path (same.symm ▸ done)⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs
