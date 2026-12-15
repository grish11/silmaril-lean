module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Logic.Hoare.Defs
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Total.Endpoints

/-! # Core endpoints from every-run Hoare specifications -/

public section
namespace Silmaril.Wasm.Execution.Core.Inversion.Structured

open Logic.Hoare Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {code : List Admin} {Q : Logic.Core.Post H}

/-- Even abrupt outcomes have their canonical form at a stopped endpoint. -/
theorem atRest_of_hwp (h : HWP P host s f code Q) :
    AtRest P host ⟨s, f, code⟩ (fun d => ∃ o, o.Ends d.code ∧ Q d.store d.frame o) :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.atRest_of_hwp h

/-- A total proof supplies at least one finite Core witness, including
traps and escaping exceptions. It does not realize every outcome in Q. -/
theorem wp_of_total (h : TWP P host s f code Q) : Logic.Core.WP P host s f code Q :=
  Proofs.Wasm.Execution.Core.Inversion.Structured.wp_of_total h

end Silmaril.Wasm.Execution.Core.Inversion.Structured
