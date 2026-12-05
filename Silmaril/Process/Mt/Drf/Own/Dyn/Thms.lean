module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Defs
public import Silmaril.Process.Mt.Drf.Own.Thms
import Silmaril.Proofs.Process.Mt.Drf.Own.Dyn

/-!
# DRF transfer with dynamic ownership: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Own/Dyn.lean`), for every
user ISA `U`, primitive table `P`, base relation `base`, start `C0` and configuration-dependent
ownership `own` with `DDisc U P base C0 own`:

* **`step_match_dyn`**: `DAbs own` is a backward simulation of `MtStep U tso` by
  `MtStep U sc` from SC-reachable configurations: a flush is matched by no SC step, every other
  step by exactly one. Ownership may move between threads at any SC step, as long as it leaves a
  thread only at that thread's synchronising steps (`DDisc.keep`, `DDisc.plain`); the moved
  bytes are then not in the old owner's buffer, which a synchronising step needs drained;
* **`reach_match_dyn`**, **`drfSc_dyn`**: every drained TSO configuration reachable from
  `C0.toTso` is SC-reachable from `C0` (endpoint recovery);
* `obs_recover_dyn`: drained observations are SC observations;
* `fault_match_dyn`, `tso_safe_dyn`, `reflects_dyn`: synchronised faults (`SyncFault`) are
  reflected; full TSO faults of undrained callers are not claimed (as in `Drf/Own`);
* `disc_dyn`: `Drf/Own`'s static fragment is the constant case.

Nothing is claimed about progress. `Drf/Own/Dyn/Example` runs an actual two-thread transfer.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own

open Silmaril.Process.Mt

variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 : MtCfg U.St γ sc.S}
  {own : MtCfg U.St γ sc.S → Owner}

/-- The start: an SC configuration stands for itself with empty buffers. -/
theorem dabs_init (C : MtCfg U.St γ sc.S) : DAbs own C C.toTso :=
  Silmaril.Proofs.Process.Mt.Own.dabs_init C

/-- **Backward simulation, one step**, with dynamic ownership. -/
theorem step_match_dyn (H : DDisc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c c' : MtCfg U.St γ tso.S} (hR : DAbs own A c)
    (hs : MtStep U tso P base c c') :
    ∃ A', DAbs own A' c' ∧ ((IsFlush c c' ∧ A' = A) ∨ MtStep U sc P base A A') :=
  Silmaril.Proofs.Process.Mt.Own.step_match_dyn H hA hR hs

/-- **Backward simulation, runs.** -/
theorem reach_match_dyn (H : DDisc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ∃ A, MtReach U sc P base C0 A ∧ DAbs own A c :=
  Silmaril.Proofs.Process.Mt.Own.reach_match_dyn H h

/-- **Drained endpoints are SC-reachable** (`Task.drfSc`'s conclusion) for the dynamically
owned fragment. -/
theorem drfSc_dyn (H : DDisc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) (hd : c.Drained) : MtReach U sc P base C0 c.ofTso :=
  let ⟨_, hA, hR⟩ := reach_match_dyn H h; abs_drained hR.1 hd ▸ hA

/-- **Observations transfer** on drained configurations. -/
theorem obs_recover_dyn (H : DDisc U P base C0 own) {Q : Option Nat × Sh γ → Prop}
    (hQ : ∀ A, MtReach U sc P base C0 A → Q (A.obs sc)) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) (hd : c.Drained) : Q (c.obs tso) :=
  let ⟨A, hA, hR⟩ := reach_match_dyn H h; obs_drained hR.1 hd ▸ hQ A hA

/-- **Synchronised faults transfer.** -/
theorem fault_match_dyn (H : DDisc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c : MtCfg U.St γ tso.S} (hR : DAbs own A c)
    (hf : SyncFault U P c) : MtFault U sc P A :=
  Silmaril.Proofs.Process.Mt.Own.fault_match_dyn H hA hR hf

/-- `DAbs`, restricted to SC-reachable configurations, satisfies `Refine`'s reflection
hypotheses (with synchronised TSO faults). -/
theorem reflects_dyn (H : DDisc U P base C0 own) :
    Reflects (MtStep U sc P base) (MtFault U sc P) (MtStep U tso P base) (SyncFault U P)
      (fun A c => MtReach U sc P base C0 A ∧ DAbs own A c) :=
  Silmaril.Proofs.Process.Mt.Own.reflects_dyn H

/-- **Safety reflects** from SC to TSO. -/
theorem tso_safe_dyn (H : DDisc U P base C0 own)
    (hsafe : ∀ A, MtReach U sc P base C0 A → ¬ MtFault U sc P A) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ¬ SyncFault U P c :=
  safe_reflect (reflects_dyn H) ⟨.refl, dabs_init C0⟩ hsafe h

/-- The static fragment is the constant case. -/
theorem disc_dyn {o : Owner} (H : Disc U P base C0 o) : DDisc U P base C0 (fun _ => o) :=
  Silmaril.Proofs.Process.Mt.Own.disc_dyn H

end Silmaril.Process.Mt.Own
