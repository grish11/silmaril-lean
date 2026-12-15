module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Defs
public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.References
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Exports

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation

open Silmaril.Wasm.Wax.Full Target ImportSchedule ImportSchedule.Preparation

theorem resolve_private {host : String} {rs : List Item} {fs : List Text.ModuleField}
    {name : Option String} {a b : Resolve.Options} {u : Text.Module} {env : Resolve.Env}
    {o : Output} (hd : a.declareRefs = b.declareRefs) (hp : layout fs = fs)
    (hx : SugarExpand.expandChecked ⟨name, ordinary host rs ++ fs⟩ = .ok u)
    (he : Resolve.spaces (Resolve.prepared a u).fields = .ok env)
    (hr : Resolve.module_ a ⟨name, ordinary host rs ++ fs⟩ = .ok o)
    (hb : Bound env [] rs) :
    ∃ o', Resolve.module_ b ⟨name, compact host rs ++ fs⟩ = .ok o' ∧
      o'.payload = o.payload ∧ o'.payload.exports = expected rs := by
  obtain ⟨v, tail, hy, ha, hc, ht⟩ := prepare_group host rs fs name a b hd u hx
  have hl : layout (Resolve.prepared a u).fields = layout (Resolve.prepared b v).fields := by
    rw [ha, hc]
    exact layout_context (layout_group host rs) [] tail
  obtain ⟨sa, sb⟩ := scheduled host rs env hb
  have wa : Scheduled env (Resolve.prepared a u).fields (expected rs) := by
    rw [ha, ← ht hp, scheduled_append_layout]
    exact sa
  have wb : Scheduled env (Resolve.prepared b v).fields (expected rs) := by
    rw [hc, ← ht hp, scheduled_append_layout]
    exact sb
  -- Applying the same witness to the reference identifies its export list.
  obtain ⟨ref, ho, old⟩ := resolve_of_schedule hx hx rfl he hr wa
  rw [hr, Except.ok.injEq] at ho
  subst ref
  obtain ⟨o', hok, h⟩ := resolve_of_schedule hx hy hl he hr wb
  exact ⟨o', hok, h.trans old.symm, congrArg Target.Module.exports h⟩

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation
