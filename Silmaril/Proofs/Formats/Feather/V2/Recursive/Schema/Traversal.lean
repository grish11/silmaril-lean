module

public import Silmaril.Formats.Feather.V2.Recursive.Schema.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Placement.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Placement.Thms
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema.Header
import Silmaril.Formats.Arrow.RecursiveSchema.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema

open Silmaril.Formats Silmaril.Formats.Arrow.RecursiveSchema
open Silmaril.Formats.Feather.V2.Recursive.Schema

variable {s : KBytes} {i depth used : Nat} {fs : List Field}

public theorem fields_iff (wf : s.wf = true) (w : FieldsAt s i fs depth used)
    (d : Nat) (xs : List Field) (n : Nat) :
    FieldsWire s d i fs.length xs n ↔ xs = fs ∧ n = used ∧ depth ≤ d ∧ Arity fs := by
  induction w generalizing d xs n with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨rfl, rfl, Nat.zero_le _, .nil⟩
    · rintro ⟨rfl, rfl, _⟩
      exact .nil
  | @cons word t p name nullable kind first children rest cd cu rd ru link hdr _ _ child tail =>
    have pos := offset_eq link
    have localHeader := header_eq wf hdr
    constructor
    · intro h
      cases h with
      | cons off node siblings =>
        have := Except.ok.inj (off.symm.trans pos)
        subst_vars
        cases node with
        | node read arity kids =>
          have := Except.ok.inj (read.symm.trans localHeader)
          subst_vars
          obtain ⟨rfl, rfl, dc, ac⟩ := (child _ _ _).mp kids
          obtain ⟨rfl, rfl, dr, ar⟩ := (tail _ _ _).mp siblings
          exact ⟨rfl, rfl, by omega, .cons arity ac ar⟩
    · rintro ⟨rfl, rfl, bound, good⟩
      cases d with
      | zero => omega
      | succ d =>
        cases good with
        | cons arity ac ar =>
          have kids := (child d _ _).mpr ⟨rfl, rfl, by omega, ac⟩
          have siblings := (tail (d + 1) _ _).mpr ⟨rfl, rfl, by omega, ar⟩
          exact .cons pos (.node (header := ⟨name, nullable, kind, first, children.length⟩)
            localHeader arity kids) siblings

variable {limits : Limits} {schema : Schema}

public theorem message_iff (w : MessageAt limits.ipc s schema depth used) (out : Schema) :
    readMessage limits s = .ok out ↔ out = schema ∧ depth ≤ limits.depth ∧
      used ≤ limits.ipc.fields ∧ Arity schema.fields := by
  obtain ⟨msg, ⟨sch⟩⟩ := w
  have root := root_eq msg sch
  have fields := fields_iff msg.header.source sch.fields limits.depth
  rw [readMessage, readMessageFor_iff]
  constructor
  · rintro ⟨first, count, n, start, wire, bound⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (start.symm.trans root))
    obtain ⟨same, rfl, fit, good⟩ := (fields _ _).mp wire
    exact ⟨congrArg Schema.mk same, fit, bound, good⟩
  · rintro ⟨rfl, fit, bound, good⟩
    exact ⟨_, _, used, root, (fields _ _).mpr ⟨rfl, rfl, fit, good⟩, bound⟩

variable {input : KBytes} {size : Nat}

public theorem frame_slice (w : FrameAt limits.ipc input size schema depth used) :
    (input.slice 8 size).toList = (input.toList.drop 8).take size := by
  exact Arrow.metadata_exact w.source ((Arrow.readEnvelope_iff _ _ _ _ w.source).mpr w.envelope)

public theorem frame_iff (w : FrameAt limits.ipc input size schema depth used)
    (out : Schema) (next : Nat) :
    readFrame limits input = .ok (out, next) ↔ out = schema ∧ next = 8 + size ∧
      depth ≤ limits.depth ∧ used ≤ limits.ipc.fields ∧ Arity schema.fields := by
  have env := (Arrow.readEnvelope_iff _ _ _ _ w.source).mpr w.envelope
  have eq : readFrame limits input =
      (readMessage limits (input.slice 8 size)).map (fun x => (x, 8 + size)) := by
    simp [readFrame, readFrameFor, readMessage, w.source, env, Except.mapError,
      bind, Except.bind, pure, Except.pure, Except.map]
  rw [eq]
  constructor
  · intro h
    cases result : readMessage limits (input.slice 8 size) with
    | error => simp [result, Except.map] at h
    | ok v =>
      simp only [result, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨same, fit⟩ := (message_iff w.message v).mp result
      exact ⟨same, rfl, fit⟩
  · rintro ⟨same, rfl, fit⟩
    rw [(message_iff w.message out).mpr ⟨same, fit⟩]
    rfl

public theorem frame_refused (w : FrameAt limits.ipc input size schema depth used) :
    (∃ e, readFrame limits input = .error e) ↔
      limits.depth < depth ∨ limits.ipc.fields < used ∨ ¬ Arity schema.fields := by
  constructor
  · rintro ⟨e, err⟩
    by_contra! fits
    obtain ⟨d, u, a⟩ := fits
    rw [(frame_iff w _ _).mpr ⟨rfl, rfl, d, u, a⟩] at err
    contradiction
  · intro bad
    cases eq : readFrame limits input with
    | error e => exact ⟨e, rfl⟩
    | ok pair =>
      obtain ⟨_, _, d, u, a⟩ := (frame_iff w pair.1 pair.2).mp eq
      rcases bad with bad | bad | bad
      · omega
      · omega
      · exact (bad a).elim

open Batch.Placement in
private theorem placed_count (w : FieldsAt s i fs depth used) (d : Nat) (start : Indices)
    (plan : Plan) (eq : placeFields (placeField d) fs start = .ok plan) :
    plan.next.node = start.node + used := by
  induction w generalizing d start plan with
  | nil =>
    simp only [placeFields, Except.ok.injEq] at eq
    rw [← eq]
    rfl
  | @cons word t p name nullable kind first children rest cd cu rd ru _ _ _ _ child tail =>
    cases d with
    | zero => simp [placeFields, placeField, bind, Except.bind] at eq
    | succ d =>
      simp only [placeFields, placeField, bind, Except.bind] at eq
      cases ok : validArity kind children.length with
      | false => simp [ok, throw] at eq
      | true =>
        cases kids : placeFields (placeField d) children (start.afterOwn kind) with
        | error => simp [ok, kids] at eq
        | ok left =>
          cases siblings : placeFields (placeField (d + 1)) rest left.next with
          | error => simp [ok, kids, siblings, pure, Except.pure] at eq
          | ok right =>
            simp [ok, kids, siblings, pure, Except.pure] at eq
            subst plan
            have a := child _ _ _ kids
            have b := tail _ _ _ siblings
            change left.next.node = start.node + 1 + cu at a
            change right.next.node = _
            omega

public theorem placement (w : FrameAt limits.ipc input size schema depth used)
    (d : depth ≤ limits.depth) (u : used ≤ limits.ipc.fields) (ok : Arity schema.fields) :
    ∃ plan, Batch.Placement.read limits input = .ok (schema, 8 + size, plan) ∧
      plan.next.node = used ∧ plan.next.buffer ≤ 2 * used ∧
      plan.fields.map Batch.Placement.FieldPlan.declaration = schema.fields := by
  have frame := (frame_iff w _ _).mpr ⟨rfl, rfl, d, u, ok⟩
  obtain ⟨plan, eq, _, cap, original⟩ := Batch.Placement.readFrame_agrees frame
  have placed : Batch.Placement.ofSchema limits.depth schema = .ok plan := by
    cases e : Batch.Placement.ofSchema limits.depth schema <;>
      simp [Batch.Placement.read, frame, Except.mapError, bind, Except.bind, e, pure, Except.pure] at eq
    rw [eq]
  obtain ⟨_, ⟨sch⟩⟩ := w.message
  have count : plan.next.node = used := by
    simpa using placed_count sch.fields limits.depth {} plan placed
  exact ⟨plan, eq, count, count ▸ cap, original⟩

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema
