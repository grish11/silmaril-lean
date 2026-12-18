module

import Silmaril.SSA.LoopConversion.SilentTransfer.Single.Thms
import Silmaril.SSA.RAGhostFree.Thms

/-!
# Compare the two loop fillings on the ghost-free RA machine

Independent client of Neel Krishnaswami’s non-atomic RA model in SSA-v2.
Each filled program needs its own closed derivation. Project the deadlock
tag out of the comparison before using ordinary RA erasure.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../docs/ssa/ssa-v2/comparisons/loop-single-outcome.md).
-/

namespace SSA.LoopConversion.SilentTransfer.ErasedClient

open Designated.SC Designated.Ref
open Designated.SC.Std (model thr specs ax)
open Nom SepAlg RAV RAGhostFree Refinement.ClosedOverPlus
open SSA.Std (sigD16)
open V029ee33c.Ref (CDerOn CRule)
open Vff77e904.SC.Std (eff)
open RunEffects.Judgment
open scoped ProdAlg

-- Taking the preimage along 'some' drops deadlock and keeps the divergence tag.
private theorem ordinary {α β : Type} (f : α → β) (o : Option (Set α)) (d : Prop) :
    ((o.map (fun s => withDeadlock s d)).map (fun s => Option.map f '' s)).map
      (fun s => some ⁻¹' s) = o.map (fun s => f '' s) := by
  cases o with
  | none => rfl
  | some s =>
    apply congrArg some
    ext y
    constructor
    · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨_, rfl⟩), eq⟩
      · exact ⟨x, hx, Option.some.inj eq⟩
      cases eq
    · rintro ⟨x, hx, rfl⟩
      exact ⟨some x, .inl ⟨x, hx, rfl⟩, rfl⟩

variable {N : Type} [DecidableEq N] [Infinite N]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr N).parts Γ l} {K : LTyR (thr N).parts Γ k}
  {J : LTyR (thr N).parts Γ m} {J' : LTyR (thr N).parts Γ m'}
  {e : CTm (thr N) Γ ξ l (.lab k)} {h : CTm (thr N) Γ ξ m' (.lab m)}
  {t : CTm (thr N) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr N) Γ ξ (.prod k m') (.lab m')}
  {X : sigD16.Ty} {r s : CTm (thr N) [] .nil (.arr X) .reg}
  {P : CAssn (thr N) []} {Q Q' : CAssn (thr N) [X]} {φ φ' : Fx}
  {ε ε' : (eff N).E []} {rules : Bool → CRule → Prop}
  {V : RA.View N} {p g w : Mem N}
  {Φ : Pool.Fill N (model N).sig (thr N).Fml (Label.holes (model N) Γ m l) → (thr N).Tr ((model N).ty X)}
  {post : Finset N → Set ((model N).ty X × Part N (Heap N) (thr N).Fml)} {D : Finset N}

-- Both regions denote the same run-typed context with the indicated hole filled.
-- The view is current on the owned part; the idle frame is arbitrary.
private theorem erasedLoops
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) (ph : Labels.Private h) (ends : Terminates J h) (one : Labels.Single J h)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq N) K J J' t u h)
    (test : V4b3f8f5b.SC.Pool.HoledRuns (model N).Mt (thr N).sem (Label.ty L J) Φ post (fun _ => ∅) D
      ((over N).erase p, emp))
    (left : Φ (Label.fill (.fix e t)) = r.den PUnit.unit)
    (right : Φ (Label.fill (h.ssubst (.fix e u))) = s.den PUnit.unit)
    (dr : CDerOn (specs N).lift (eff N) (ax N) rules (.reg .part (.arr X Q φ) r P ε))
    (ds : CDerOn (specs N).lift (eff N) (ax N) rules (.reg .part (.arr X Q' φ') s P ε'))
    (hp : (V, p) ∈ (over N).upPre (entries P)) (hj : Join p g w) :
    ¬ RPoolFaults (mach N) (target r, Views.init V) w ∧
      (outR (mach N) (target r, Views.init V) w).map (fun O => Option.map (over N).eraseRun '' O) =
        (outR (mach N) (target s, Views.init V) w).map (fun O => Option.map (over N).eraseRun '' O) ∧
      ¬ RPoolFaults (mach N) (target s, Views.init V) w := by
  obtain ⟨_, er, safeR⟩ := outcomes dr hp hj
  obtain ⟨_, es, safeS⟩ := outcomes ds hp hj
  refine ⟨safeR, ?_, safeS⟩
  rw [← er, ← es]
  have current : (overT N).CurAt V ((over N).erase p) w := ⟨p, ⟨g, join_comm hj⟩, rfl, hp.2⟩
  have both := (simulation_ra_closed_of_single ve vt vu vh ph ends one sq (overT N)).test test current
  rw [left, right] at both
  have projected := congrArg (Option.map (fun O => some ⁻¹' O)) both
  simp only [closed, erased, outRPlus, ordinary] at projected
  exact projected

end SSA.LoopConversion.SilentTransfer.ErasedClient
