module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Steps
import Silmaril.Proofs.SSA.FairPools.Polling.Flag
import Silmaril.Proofs.SSA.FairPools.Polling.Loop

/-! # Fair polling of ordinary data in Neel Krishnaswami's release/acquire memory -/

public section
namespace SSA.FairPools.Polling
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root a x : A}
  {c d : State A X} {i j : Thr A} {B : Finset A} {o : Option (A × ℕ)}
  {p : Trace root PUnit} {obs : ℕ → Option ℕ}

/-- These observations neither add nor remove possible data reads. -/
theorem read_iff {κ} (ht : c.pool.tree i = some (Tree.node (load x) κ)) :
    FairPools.Spin.Tick root c i B d o ↔ B = ∅ ∧ o = none ∧ ∃ r, Sample root c i x r d :=
  ⟨Proofs.observes ht, by rintro ⟨rfl,rfl,_,h⟩; exact Proofs.takes h⟩

theorem samples_exist (p : Trace root X) (i : Thr A) (x : A) : ∃ f, Samples p i x f :=
  Proofs.samples p i x

/-- In a well-formed memory a read of a live address always admits
the newest message. -/
theorem current {κ} (ht : c.pool.tree i = some (Tree.node (load x) κ))
    (hw : c.mem.WF) (hx : x ∈ c.mem.heap.dom) : ∃ d, Sample root c i x (c.mem.clock.ts x) d :=
  Proofs.current ht hw hx

theorem Latest.propagates {q : Trace root X} (h : Latest q x obs) : Propagates q x obs := by
  rintro b ⟨t, ht⟩
  exact ⟨t, fun k r hk he => (h k r he).symm ▸ (ht k hk).2⟩

/-- A live polling thread eventually observes the stable publication and returns.
There is no latency bound and no hypothesis on CAS probes. -/
theorem returns {n : ℕ} (ht : (p.state n).pool.tree i = some (loop x))
    (hw : (p.state 0).mem.WF) (hf : p.fair .weak) (hs : Samples p i x obs)
    (hm : Propagates p x obs) (ho : Signalled p x) :
    ∃ k r U, n ≤ k ∧ p.pick k = i ∧ obs k = some r ∧
      ((p.state k).mem.log x).msg r = some (.num 1,U) ∧
      (p.state (k+1)).pool.tree i = some (Tree.ret PUnit.unit) :=
  Proofs.returns ht hw hf hs hm ho

/-- Reach the example state using an actual fresh fork and one child write. -/
theorem fork_write (root x : A) :
    ∃ a d, root ≠ a ∧ x ≠ a ∧ Takes root (startFlag root x) Thr.main {a} d ∧
      Takes root d (.inl a) ∅ (afterWrite root a x) :=
  Proofs.fork_write root x

/-- The stale read and the child read repeat the exact state. A current parent read returns and advances its view. -/
theorem alternatives (h : root ≠ a) :
    let c := afterWrite root a x
    c.mem.WF ∧ c.pool.tree Thr.main = some (loop x) ∧
      Sample root c Thr.main x 0 c ∧ Sample root c (.inl a) x 1 c ∧
      ∃ d, Sample root c Thr.main x 1 d ∧ d.pool.tree Thr.main = some (Tree.ret PUnit.unit) ∧
        (d.mem.view (.inl root)).ts x = 1 :=
  Proofs.alternatives h

end
end SSA.FairPools.Polling
