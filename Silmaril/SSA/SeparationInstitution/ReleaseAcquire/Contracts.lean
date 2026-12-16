module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Defs

/-! # Interpreting terms at admissible release/acquire starts -/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {μ : Mode} {names : Finset A} {c : (Std.thr A).Tr X} {P : Set (Heap A)} {Q : Set (X × Heap A)}

theorem runs_iff :
    Runs μ names c P Q ↔ ∀ s : Start A, ∀ h ∈ P, s.admits names h → result μ s c Q :=
  Native.contract_iff _ _ _ _

theorem compiled_iff {N : Type} (lower : N → (Std.thr A).Tr X) (t : N) :
    Compiled lower μ names t P Q ↔ Runs μ names (lower t) P Q :=
  Native.implemented_iff _ _ _ _ _

theorem Runs.forget (hr : Runs .tot names c P Q) : Runs .part names c P Q :=
  runs_iff.mpr fun s h hp ha => (runs_iff.mp hr s h hp ha).toCorrect

theorem Runs.certified (hr : Runs μ names c P Q) : CertifiedOn names c P := by
  cases μ
  · exact fun s h hp ha => (runs_iff.mp hr s h hp ha).certified
  · exact fun s h hp ha => (runs_iff.mp hr.forget s h hp ha).certified

theorem Runs.initial (hr : Runs μ ∅ c P Q) (root : A) {h g w : Heap A}
    (hp : h ∈ P) (hj : Join h g w) : result μ ⟨root, Memory.initial w, g⟩ c Q :=
  runs_iff.mp hr _ h hp ⟨Finset.empty_subset _, initial_wf w, hj, initial_visible⟩

/-- The bridge's equality compares fault, divergence and bound exits.
In particular it applies again at every reachable prefix. -/
theorem Runs.observations (hr : Runs μ names c P Q) {s : Start A} {h : Heap A} (hp : h ∈ P)
    (ha : s.admits names h) {B : Finset A} {d : Config A X}
    (hd : Run s.root (startAt s.root c s.memory) B d) :
    out s.root d = (Std.model A).Mt.withSched.out (run d.pool) d.mem.heap :=
  out_eq (run_certified (hr.certified s h hp ha) hd)

theorem Standard.transfer (hr : Standard μ c P Q) (hc : CertifiedOn names c P) : Runs μ names c P Q := by
  cases μ
  · exact runs_iff.mpr fun s h hp ha => correct_of_triple (hc s h hp ha) hp ha.2.2.1 ((Native.runs_iff ..).mp hr)
  · exact runs_iff.mpr fun s h hp ha => total_of_triple (hc s h hp ha) hp ha.2.2.1 ((Native.runs_iff ..).mp hr)

variable {T : Std.sig.Ty} {L : CAssn (Std.thr A) [T]} {U : CAssn (Std.thr A) []}
  {φ : Fx} {r : CTm (Std.thr A) [] (.arr T) .reg}

theorem closed_partial (hr : Concurrent.Region .part (.arr T L φ) r U) :
    Runs .part ∅ (r.den PUnit.unit) (entry (U.sat PUnit.unit))
      (Machine.plus (exitPost L (Obs.obs ⊤ ∅))) :=
  runs_iff.mpr fun _ _ hp ha => valid_correct (Concurrent.region_part.mp hr) ha.2.1 ha.2.2.1 ha.2.2.2 hp

theorem closed_total (hr : Concurrent.Region .tot (.arr T ((obsA (Std.thr A) [T] ⊤ ∅).star L) φ) r U) :
    Runs .tot ∅ (r.den PUnit.unit) (entry (U.sat PUnit.unit)) (Machine.plus (exitPostT L)) :=
  runs_iff.mpr fun _ _ hp ha => valid_total (Concurrent.region_tot.mp hr) ha.2.1 ha.2.2.1 ha.2.2.2 hp

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire
