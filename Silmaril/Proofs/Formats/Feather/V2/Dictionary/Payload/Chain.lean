module

public import Silmaril.Formats.Feather.V2.Dictionary.Payload.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload.Column
import Silmaril.Formats.Feather.V2.Dictionary.Updates.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload

open Silmaril.Formats
open Arrow (FileBlock)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.Stream (DictionaryValues utf8?)
open Arrow.Dictionary.Stream.Internal (readColumn valueField)
open Arrow.Dictionary.File.Delta (Update)
open Arrow.Dictionary.File.Delta.Internal (Budget checkUpdate checkDeltas decode loadDeltas)
open Silmaril.Formats.Feather.V2.Dictionary.Updates
open Silmaril.Formats.Feather.V2.Dictionary.Payload

variable {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {f : Field} {delta : Bool}
  {i size : Nat} {b next : Budget} {d : FileBlock} {ds : List FileBlock}
  {m : BatchMessage} {xs : DictionaryValues} {es : List Entry} {vs : List DictionaryValues}

private theorem untag (xs : DictionaryValues) : (tagged xs).map utf8? = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [tagged, utf8?]

public theorem decode_eq (u : Update lim input f delta) (i : Nat) :
    (decode i u).map Subtype.val =
      ((readColumn lim input (u.descriptor.offset + u.descriptor.metadataLength) u.block.message
        valueField).map (·.map utf8?)).mapError (fun e => .dictionary i u.descriptor.offset (.message e)) := by
  unfold decode
  dsimp only
  split <;> simp_all [Except.map, Except.mapError, pure, Except.pure]
  rfl

public theorem decoded (wf : input.wf = true) (u : Update lim input f delta) (i : Nat)
    (h : ValuesAt lim.ipc input (entry u) xs) :
    ∃ values, decode i u = .ok values ∧ values.val = xs := by
  obtain ⟨w, slots⟩ := h
  have read := (read_iff wf w).mpr slots
  simp only [entry] at read
  have eq := decode_eq u i
  rw [read] at eq
  cases hd : decode i u with
  | error => simp [hd, Except.map, Except.mapError] at eq
  | ok values =>
    exact ⟨values, rfl, by simpa [hd, Except.map, Except.mapError, untag] using eq⟩

public theorem update (wf : input.wf = true) (frame : FrameAt lim.ipc input d.offset size m)
    (pass : step lim.ipc f delta i d size m b = .ok next) (h : ValuesAt lim.ipc input (d, m) xs) :
    ∃ u, checkUpdate lim input f delta i d b = .ok (u, next) ∧ entry u.val = (d, m) ∧
      ∃ values, decode i u.val = .ok values ∧ values.val = xs := by
  obtain ⟨u, checked, eq⟩ := accepted wf frame pass
  exact ⟨u, checked, eq, decoded wf u.val i (eq.symm ▸ h)⟩

public theorem loaded (wf : input.wf = true) (us : List (Update lim input f true))
    (i : Nat) (base : Array (Option String)) (h : List.Forall₂ (ValuesAt lim.ipc input) (us.map entry) vs) :
    ∃ final, loadDeltas i base us = .ok final ∧ final.val.toList = base.toList ++ vs.flatten := by
  induction us generalizing i base vs with
  | nil =>
    cases h
    rw [loadDeltas]
    exact ⟨_, rfl, by simp⟩
  | cons u us ih =>
    cases h with
    | cons head tail =>
      obtain ⟨values, read, same⟩ := decoded wf u i head
      obtain ⟨final, suffix, appended⟩ := ih (i + 1) (base ++ values.val) tail
      simp only [loadDeltas, read, suffix, bind, Except.bind, pure, Except.pure]
      refine ⟨_, rfl, ?_⟩
      simpa only [Array.toList_appendList, same, List.flatten_cons, List.append_assoc] using appended

public theorem deltas (wf : input.wf = true) (base : Array (Option String))
    (r : Replay lim.ipc input f true i b ds (.ok (es, next)))
    (h : List.Forall₂ (ValuesAt lim.ipc input) es vs) :
    ∃ us, checkDeltas lim input f i b ds = .ok us ∧ us.val.map entry = es ∧
      ∃ final, loadDeltas i base us.val = .ok final ∧ final.val.toList = base.toList ++ vs.flatten := by
  have pre := deltas_eq wf r
  cases hd : checkDeltas lim input f i b ds with
  | error => simp [hd, Except.map] at pre
  | ok us =>
    have same : us.val.map entry = es := by simpa [hd, Except.map] using pre
    exact ⟨us, rfl, same, loaded wf us.val i base (same.symm ▸ h)⟩

private theorem length_eq {ipc : Arrow.Limits} {e : Entry} (h : ValuesAt ipc input e xs) :
    xs.length = e.2.metadata.rowCount := by
  obtain ⟨w, values⟩ := h
  have fits := w.fits.2.2.1 (valueField, w.node) (by simp [w.nodes])
  exact (values.slots.length_eq.symm.trans List.length_range).trans fits.1

public theorem entry_count {ipc : Arrow.Limits}
    (r : Replay ipc input f delta i b ds (.ok (es, next)))
    (h : List.Forall₂ (ValuesAt ipc input) es vs) :
    next.size = b.size + vs.flatten.length ∧ next.entries + vs.flatten.length = b.entries := by
  have count : vs.flatten.length = (es.map fun e => e.2.metadata.rowCount).sum := by
    clear r
    induction h with
    | nil => rfl
    | cons head _ ih => simp only [List.flatten_cons, List.length_append, length_eq head,
        ih, List.map_cons, List.sum_cons]
  obtain ⟨_, _, entries, _, size⟩ := charges r
  exact ⟨count ▸ size, count ▸ entries⟩

public theorem chain {limits : Arrow.Dictionary.File.Delta.Limits} {e : Entry}
    (v : FooterVector limits.file.ipc input (d :: ds))
    (r : Replay limits.file.ipc input f false 0 (initial limits) (d :: ds) (.ok (e :: es, next)))
    (base : ValuesAt limits.file.ipc input e xs)
    (adds : List.Forall₂ (ValuesAt limits.file.ipc input) es vs) :
    ∃ u n us, checkUpdate limits.file input f false 0 d (initial limits) = .ok (u, n) ∧
      checkDeltas limits.file input f 1 n ds = .ok us ∧ entry u.val = e ∧ us.val.map entry = es ∧
      ∃ values, decode 0 u.val = .ok values ∧ values.val = xs ∧
        ∃ final, loadDeltas 1 values.val.toArray us.val = .ok final ∧
          final.val.toList = xs ++ vs.flatten := by
  have pre := preflight_eq v r
  cases hb : checkUpdate limits.file input f false 0 d (initial limits) with
  | error => simp [hb, Except.bind, Except.map] at pre
  | ok pair =>
    obtain ⟨u, n⟩ := pair
    cases hd : checkDeltas limits.file input f 1 n ds with
    | error => simp [hb, hd, Except.bind, Except.map] at pre
    | ok us =>
      simp [hb, hd, Except.bind, Except.map] at pre
      obtain ⟨one, more⟩ := pre
      obtain ⟨values, read, same⟩ := decoded v.span.source u.val 0 (one.symm ▸ base)
      obtain ⟨final, load, many⟩ := loaded v.span.source us.val 1 values.val.toArray (more.symm ▸ adds)
      exact ⟨u, n, us, rfl, hd, one, more, values, read, same, final, load, by simpa [same] using many⟩

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload
