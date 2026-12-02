module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.SharedCapture.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortSharedCapture

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem captures : CaptureContext Scope resources := .cons (.shared .boolean) .nil

theorem capture_transport (env : Env GF Scope) (source receiver : NaInvPoolName) :
    typeCtx source (resources.interp env) ⊢ typeCtx receiver (resources.interp env) :=
  captures.send env source receiver

theorem read_body : closure.BodyValid signature [] resources GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample.read_body

/-- Open S-fn for the actual closure that dereferences the shared capture. -/
theorem shared_capture_intro : (closure.instruction signature [] localLifetimes resources).Valid GF :=
  closure.valid signature captures read_body

theorem send_with_sync_assumption (env : Env GF Scope)
    (available : TraitContext.Satisfied [(.sync, outerVar)] env) :
    Send ((Ty.shared loan outer).interp env).ty :=
  (HasTrait.sharedSend (HasTrait.var List.mem_cons_self)).sound env available

theorem copy_only_outer : HasTrait copyOnly .copy outer := .var List.mem_cons_self

theorem no_sync_from_copy : ¬ HasTrait copyOnly .sync outer := by
  intro witness
  cases witness with | var member => simp [copyOnly] at member

theorem no_send_from_copy : ¬ HasTrait copyOnly .send (.shared loan outer) := by
  intro witness
  cases witness with | sharedSend sync => exact no_sync_from_copy sync

theorem copy_open_reference : HasTrait [] .copy (.shared loan outer) := .sharedCopy loan outer

/-- The inner reference is Copy, while its own Sync would require Sync
of the free type. The outer reference therefore has no capture witness. -/
theorem copy_reference_insufficient : ¬ CaptureTy Scope (.shared loan (.shared loan outer)) := by
  intro witness
  cases witness with
  | shared sync => cases sync with | sharedSync base => cases base with | var member => nomatch member

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample
