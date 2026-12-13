module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule

open Silmaril Silmaril.Wasm.Wax.Full

private theorem map_bind {α β γ : Type} (x : Bridge.Res α)
    (f : α → Bridge.Res β) (g : β → γ) :
    (x >>= f).map g = (x >>= fun a => (f a).map g) := by
  cases x <;> rfl

/-- Updating exports commutes with embedding. Use the bridge inverse to
avoid reproving its index bounds or its instruction correspondence. -/
theorem core_exports {t : Target.Module} {m : Wasm.Module} {l : Bridge.Layout}
    (hc : Bridge.toCoreModule t = .ok (m, l)) (es : List Wasm.Export) :
    Bridge.toCoreModule { t with exports := es.map Bridge.toTargetExport } =
      .ok ({ m with exports := es }, l) := by
  apply Bridge.toCoreModule_toTargetModule
  have eqn : Bridge.toTargetModule { m with exports := es } l =
      (Bridge.toTargetModule m l).map (fun r => { r with exports := es.map Bridge.toTargetExport }) := by
    simp only [Bridge.toTargetModule, map_bind]
    rfl
  rw [eqn, Bridge.toTargetModule_toCoreModule hc]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule
