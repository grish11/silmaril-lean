module

public import Silmaril.SSA.FairPools.Ageing.Defs
import Silmaril.Proofs.SSA.FairPools.Ageing.Blocking
import Silmaril.Proofs.SSA.FairPools.Ageing.Strong
import Silmaril.Proofs.SSA.FairPools.Ageing.Replay

/-! # Scheduling on Neel Krishnaswami's blocking lock table -/

public section
universe u
namespace SSA.FairPools
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i j : Thr A} {B : Finset A} {ℓ : A}
  {c d : St A S X × W} {p : ℕ → St A S X × W} {a : ℕ → Thr A}

/-- Only a competing acquire can disable an eligible thread that is
not selected. A fresh fork cannot make the target of a join live again. -/
theorem Round.disables (r : Round M c i B d) (hn : j ≠ i)
    (he : j ∈ c.1.enabled) (hb : j ∉ d.1.enabled) :
    ∃ ℓ, Requests c.1 j ℓ ∧ Requests c.1 i ℓ :=
  Proofs.disabled r hn he hb

/-- Enabled-only ageing prevents even intermittent starvation on
arbitrarily growing source pools. It can fail on other availability traces. -/
theorem Aged.strong (r : Path M c p a) (ag : Aged p a) :
    Strong (fun n i => i ∈ (p n).1.enabled) a :=
  Proofs.aged_strong r ag

/-- Replay a strongly fair schedule by counting, for each thread, its
eligible turns before its next selection. -/
theorem Strong.ageing {ι : Type*} [DecidableEq ι] {P E : ℕ → Finset ι} {pick : ℕ → ι}
    (hf : Strong (fun k i => i ∈ E k) pick) (hp : ∀ k, E k ⊆ P k) (ha : ∀ k, pick k ∈ E k) :
    ∃ z, Ageing P E pick z :=
  Proofs.strong_replay hp ha hf

theorem agePrefix_iff {ι : Type*} [DecidableEq ι] {P E : ℕ → Finset ι} {pick : ℕ → ι} {n : ℕ} :
    AgePrefix P E pick n ↔ ∀ k, k < n → E k ⊆ P k ∧ pick k ∈ E k :=
  Proofs.prefix_iff

/-- The integer scheduler of the fork plan realizes exactly strong
fairness on infinite sequences of completed source turns. -/
theorem Path.aged_iff (r : Path M c p a) : Aged p a ↔ Strong (fun k i => i ∈ (p k).1.enabled) a :=
  ⟨Aged.strong r, fun hf => hf.ageing (fun _ _ h =>
    St.mem_threads.mpr ⟨_,(St.mem_enabled.mp h).choose_spec.1⟩) (fun k => (r.2 k).choose_spec.1)⟩

theorem Path.aged_iff_scheduled (r : Path M c p a) :
    Aged p a ↔ Scheduled .strong (fun k => (p k).1.enabled) a :=
  ⟨fun h => scheduled_iff.mpr ⟨fun k => (r.2 k).choose_spec.1,r.aged_iff.mp h⟩,
   fun h => r.aged_iff.mpr h.fair⟩

end SSA.FairPools
