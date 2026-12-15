module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Logic.Hoare.Defs
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Logic.Hoare.Thms

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Logic.Hoare Silmaril.Wasm.Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {code : List Admin} {Q : Logic.Core.Post H}

private theorem normalize {o : Logic.Core.Outcome} (h : Exits o code) :
    ∃ b, Steps P host ⟨s, f, code⟩ ⟨s, f, b⟩ ∧ o.Ends b := by
  cases o with
  | normal | br | ret | tail => exact ⟨code, .refl, h⟩
  | tailNull => exact h.elim
  | trap =>
    obtain ⟨vs, rest, rfl⟩ := h
    have step := (Entry.Invocation.continuation_iff (P := P) (host := host) (r := .trap)
      (ws := vs) (rest := rest) (dest := ⟨s, f, [.trap]⟩) (fun _ => Step.trap_stuck)).mpr rfl
    exact ⟨[.trap], by simpa [Result.toAdmin] using step, rfl⟩
  | throw addr =>
    obtain ⟨vs, rest, rfl⟩ := h
    exact ⟨throwing addr, (Entry.Invocation.continuation_iff (r := .throw addr)
      (fun _ => Step.throwing_stuck)).mpr rfl, rfl⟩

theorem atRest_of_hwp (h : HWP P host s f code Q) :
    AtRest P host ⟨s, f, code⟩ (fun d => ∃ o, o.Ends d.code ∧ Q d.store d.frame o) := by
  intro d run done
  rcases h.sound run with ⟨_, st⟩ | ⟨o, exit, post⟩
  · exact (done _ st).elim
  obtain ⟨b, steps, ends⟩ := normalize (P := P) (host := host) (s := d.store) (f := d.frame) exit
  rcases steps.cases_head with eq | ⟨_, st, _⟩
  · exact ⟨o, (Config.mk.inj eq).2.2.symm ▸ ends, post⟩
  · exact (done _ st).elim

theorem wp_of_total (h : TWP P host s f code Q) : Logic.Core.WP P host s f code Q := by
  have go : ∀ c, TSafe P host Q c → Logic.Core.WP P host c.store c.frame c.code Q := by
    intro c safe
    induction safe with
    | @exit d o he hq =>
      obtain ⟨b, run, ends⟩ := normalize (P := P) (host := host) (s := d.store) (f := d.frame) he
      exact ⟨_, _, b, o, run, ends, hq⟩
    | step progress _ ih =>
      obtain ⟨d, st⟩ := progress
      obtain ⟨t, g, b, o, run, ends, post⟩ := ih d st
      exact ⟨t, g, b, o, .head st run, ends, post⟩
  exact go _ h

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured
