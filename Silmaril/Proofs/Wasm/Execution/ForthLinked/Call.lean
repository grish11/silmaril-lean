module

public import Silmaril.Wasm.Execution.ForthLinked.Spec
public import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.Execution.Core.Sim.SetFuncs
import Silmaril.Wasm.Jco.Real.Step.Thms

/-! Lifting real invocations through a call site and preserving the installed code. -/

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthLinked

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.ForthLinked
open Silmaril.Wasm.Numerics Silmaril.Wasm.Validation

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {s t : Store H} {f g : Frame} {a b : Nat} {r : Result}

private theorem step_prefix (keep : KeepsFunctions host) {c c' : Config H}
    (h : Step P host c c') : c.store.funcs <+: c'.store.funcs := by
  induction h with
  | «variable» h => rw [h.funcs_eq]
  | table h => rw [h.funcs_eq]
  | memory h => rw [h.funcs_eq]
  | reference h => rw [h.funcs_eq]
  | aggregate h => rw [h.funcs_eq]
  | ctxtInstrs _ _ ih => exact ih
  | ctxtLabel _ ih => exact ih
  | ctxtHandler _ ih => exact ih
  | ctxtFrame _ ih => exact ih
  | callRefHost _ _ _ _ _ hh => exact keep _ _ _ _ _ hh
  | _ => exact List.prefix_refl _

theorem steps_prefix (keep : KeepsFunctions host) {c c' : Config H}
    (h : Steps P host c c') : c.store.funcs <+: c'.store.funcs := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ hs ih => exact ih.trans (step_prefix keep hs)

theorem installed_of_prefix (hi : Installed s a b) (hp : s.funcs <+: t.funcs) :
    Installed t a b := by
  obtain ⟨fs, eq⟩ := hp
  have get {i : Nat} {fi : FuncInst H} (h : s.funcs[i]? = some fi) :
      t.funcs[i]? = some fi := by
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
  obtain ⟨⟨fi, hw⟩, he, hr⟩ := hi
  exact ⟨⟨fi, get hw⟩, get he, get hr⟩

/-- Replay the invocation under the caller's frame, including non-value results. -/
theorem call_steps {idx : FuncIdx} {vs : List Val} {fi : FuncInst H}
    (hx : f.module.funcs[idx.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (run : Steps P host (invoke s a vs) ⟨t, {}, r.toAdmin⟩) :
    Steps P host ⟨s, f, vals vs ++ [.plain (.call idx)]⟩ ⟨t, f, r.toAdmin⟩ := by
  have h := Silmaril.Proofs.Wasm.Jco.Real.Steps.reframe run
    (Silmaril.Proofs.Wasm.Jco.Real.invoke_topOK s a vs)
  have cont := h.2.2 f
  simp only [invoke, hf, Option.map_some, Option.getD_some] at cont
  have start := (Step.call (P := P) (host := host) hx hf).steps.ctxtInstrs (vs := vs) (rest := [])
  simp only [List.append_nil] at start
  exact start.trans cont

theorem exitLabel : Step P host ⟨s, f, [.label 1 [] r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values => exact .labelVals
  | trap => exact .trapLabel
  | throw => exact .throwRefLabel

private theorem exitFrame (len : ∀ vs, r = .values vs → vs.length = 1) :
    Step P host ⟨s, f, [.frame 1 g r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values vs => exact .frameVals (len vs rfl)
  | trap => exact .trapFrame
  | throw => exact .throwRefFrame

theorem invoke_body {dt : DefType} {mi : ModuleInst} {fn : Func} {vs : List Val}
    {ps : List CValType} {rt : CValType}
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm fn⟩)
    (he : Expand dt (Ty.funcOf ps [rt])) (argc : vs.length = ps.length)
    (len : ∀ rs, r = .values rs → rs.length = 1)
    (body : Steps P host ⟨s, Frame.forCall mi vs fn.locals, expression fn.body⟩
      ⟨t, g, r.toAdmin⟩) : Steps P host (invoke s a vs) ⟨t, {}, r.toAdmin⟩ := by
  have start : Step P host (invoke s a vs)
      ⟨s, {}, [.frame 1 (Frame.forCall mi vs fn.locals) [.label 1 [] (expression fn.body)]]⟩ :=
    Step.callRefFunc (vs := vs) (c := .callRefType _) trivial hf he
      (by simpa only [Ty.length_ofList] using argc) rfl
  exact start.steps.trans ((Steps.frame (body.label.tail exitLabel)).tail (exitFrame len))

end Silmaril.Proofs.Wasm.Execution.ForthLinked
