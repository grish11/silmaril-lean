module

public import Silmaril.Formats.Feather.V2.Dictionary.Updates.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates.Metadata
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates

open Silmaril.Formats
open Arrow (FileBlock)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File.Delta (OpenError Update)
open Arrow.Dictionary.File.Delta.Internal (Budget checkUpdate checkDeltas)
open Silmaril.Formats.Feather.V2.Dictionary.Updates

variable {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {f : Field} {delta : Bool}
  {i size : Nat} {d : FileBlock} {ds : List FileBlock} {b : Budget} {m : BatchMessage}

private theorem block_eq (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m)
    (descr : Arrow.Error → OpenError) (msg : Arrow.Dictionary.Stream.Error → OpenError) :
    (Arrow.Dictionary.File.Internal.checkBlockWith descr msg lim input d).map (·.message) =
      if 8 + size ≠ d.metadataLength then .error (descr (.malformed .metadataLength))
      else if m.bodyLength ≠ d.bodyLength then .error (descr (.malformed .bodyLength))
      else .ok m := by
  have env := (Arrow.readEnvelope_iff _ _ _ _ wf).mpr w.envelope
  have md := metadata w.header
  unfold Arrow.Dictionary.File.Internal.checkBlockWith Arrow.Dictionary.File.Internal.checkBlockUsing
  split
  · simp_all
  · simp_all
  · rename_i n hn
    have : n = size := Arrow.Envelope.metadata.inj (Except.ok.inj (hn.symm.trans env))
    subst n
    by_cases extent : 8 + size = d.metadataLength
    · simp only [dite_eq_left extent, ite_eq_right (not_not.mpr extent)]
      split
      · simp_all
      · rename_i x hx
        have : x = m := Except.ok.inj (hx.symm.trans md)
        subst x
        by_cases body : m.bodyLength = d.bodyLength <;> simp [body, Except.map] <;> rfl
    · simp [extent, Except.map]; rfl

public theorem update_eq (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m) :
    (checkUpdate lim input f delta i d b).map (fun (u, next) => (entry u.val, next)) =
      (step lim.ipc f delta i d size m b).map (fun next => ((d, m), next)) := by
  let fail := OpenError.dictionary i d.offset
  let descr := fail ∘ Arrow.Dictionary.File.Delta.DictionaryError.descriptor
  let msg := fail ∘ Arrow.Dictionary.File.Delta.DictionaryError.message
  have h := block_eq wf w descr msg
  unfold checkUpdate
  dsimp only [descr, msg, fail] at h
  dsimp only
  generalize Arrow.Dictionary.File.Internal.checkBlockWith _ _ lim input d = result at h ⊢
  unfold step
  by_cases extent : 8 + size = d.metadataLength
  swap
  · cases result <;> simp_all [Except.map, bind, Except.bind]
  by_cases len : m.bodyLength = d.bodyLength
  swap
  · cases result <;> simp_all [Except.map, bind, Except.bind]
  simp only [ite_eq_right (not_not.mpr extent), ite_eq_right (not_not.mpr len)] at h ⊢
  cases result with
  | error => cases h
  | ok block =>
    have same : block.message = m := Except.ok.inj h
    subst m
    simp only [bind, Except.bind]
    split
    · rename_i role
      simp [role, Except.map]; rfl
    · rename_i id flag role
      simp only [role]
      by_cases ids : id = f.id
      swap
      · simp [ids, Except.map]; rfl
      by_cases flags : flag = delta
      swap
      · simp [ids, flags, Except.map]; rfl
      simp only [dite_eq_left ids, dite_eq_left flags, ite_eq_right (not_not.mpr ids),
        ite_eq_right (not_not.mpr flags), Budget.debit, Budget.debitSize]
      repeat first | rfl | split_ifs

public theorem refused {e : OpenError} (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m)
    (bad : step lim.ipc f delta i d size m b = .error e) :
    checkUpdate lim input f delta i d b = .error e := by
  have h := update_eq (f := f) (delta := delta) (i := i) (b := b) wf w
  rw [bad] at h
  cases hu : checkUpdate lim input f delta i d b <;> simp_all [Except.map]

public theorem accepted {next : Budget} (wf : input.wf = true) (w : FrameAt lim.ipc input d.offset size m)
    (ok : step lim.ipc f delta i d size m b = .ok next) :
    ∃ u, checkUpdate lim input f delta i d b = .ok (u, next) ∧ entry u.val = (d, m) := by
  have h := update_eq (f := f) (delta := delta) (i := i) (b := b) wf w
  rw [ok] at h
  cases hu : checkUpdate lim input f delta i d b with
  | error => simp [hu, Except.map] at h
  | ok pair =>
    obtain ⟨u, n⟩ := pair
    simp [hu, Except.map] at h
    exact ⟨u, by rw [h.2], h.1⟩

variable {r : Except OpenError (List Entry × Budget)}

public theorem deltas_eq (wf : input.wf = true) (w : Replay lim.ipc input f true i b ds r) :
    (checkDeltas lim input f i b ds).map (fun us => us.val.map entry) = r.map Prod.fst := by
  induction ds generalizing i b r with
  | nil => cases w; rfl
  | cons d ds ih =>
    cases w with
    | refused frame bad =>
      rw [checkDeltas, refused wf frame bad]
      rfl
    | more frame ok tail =>
      rename_i n result
      obtain ⟨u, hu, head⟩ := accepted wf frame ok
      have rest := ih tail
      rw [checkDeltas, hu]
      simp only [bind, Except.bind]
      cases result <;> cases hs : checkDeltas lim input f (i + 1) n ds <;>
        simp_all [Except.map, pure, Except.pure]

public theorem preflight_eq {limits : Arrow.Dictionary.File.Delta.Limits}
    (v : FooterVector limits.file.ipc input (d :: ds))
    (w : Replay limits.file.ipc input f false 0 (initial limits) (d :: ds) r) :
    ((checkUpdate limits.file input f false 0 d (initial limits)).bind fun (base, next) =>
      (checkDeltas limits.file input f 1 next ds).map fun us => entry base.val :: us.val.map entry) =
      r.map Prod.fst := by
  cases w with
  | refused frame bad =>
    rw [refused v.span.source frame bad]
    rfl
  | more frame ok tail =>
    rename_i n result
    obtain ⟨u, hu, head⟩ := accepted v.span.source frame ok
    have rest := deltas_eq v.span.source tail
    rw [hu]
    simp only [Except.bind]
    cases result <;> cases hs : checkDeltas limits.file input f 1 n ds <;> simp_all [Except.map]

public theorem entry_injective (u v : Update lim input f delta) (e : entry u = entry v) : u = v := by
  rcases u with ⟨a, ⟨x, _, _, _⟩, _⟩
  rcases v with ⟨c, ⟨y, _, _, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rfl

public theorem step_iff {ipc : Arrow.Limits} {next : Budget} :
    step ipc f delta i d size m b = .ok next ↔
      8 + size = d.metadataLength ∧ m.bodyLength = d.bodyLength ∧
      m.kind = .dictionary f.id delta ∧ m.bodyLength ≤ ipc.bodyBytes ∧
      m.bodyLength ≤ b.bytes ∧ m.metadata.rowCount ≤ b.entries ∧
      b.size + m.metadata.rowCount ≤ b.work ∧
      next = ⟨b.bytes - m.bodyLength, b.entries - m.metadata.rowCount,
        b.work - (b.size + m.metadata.rowCount), b.size + m.metadata.rowCount⟩ := by
  constructor
  · intro h
    unfold step at h
    dsimp only at h
    repeat first | contradiction | split at h
    cases Except.ok.inj h
    simp_all
  · rintro ⟨extent, len, kind, body, bytes, rows, cost, rfl⟩
    simp [step, extent, ← len, kind, Nat.not_lt.mpr body, Nat.not_lt.mpr bytes,
      Nat.not_lt.mpr rows, Nat.not_lt.mpr cost]

private theorem debit_exact {ipc : Arrow.Limits} {next : Budget}
    (h : step ipc f delta i d size m b = .ok next) :
    next.bytes + m.bodyLength = b.bytes ∧ next.entries + m.metadata.rowCount = b.entries ∧
    next.work + next.size = b.work ∧ next.size = b.size + m.metadata.rowCount := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step_iff.mp h
  dsimp only
  omega

public theorem charges {ipc : Arrow.Limits} {xs : List Entry} {rest : Budget}
    (w : Replay ipc input f delta i b ds (.ok (xs, rest))) :
    xs.map Prod.fst = ds ∧
    rest.bytes + (xs.map fun e => e.2.bodyLength).sum = b.bytes ∧
    rest.entries + (xs.map fun e => e.2.metadata.rowCount).sum = b.entries ∧
    rest.work + work b.size xs = b.work ∧
    rest.size = b.size + (xs.map fun e => e.2.metadata.rowCount).sum := by
  generalize eq : Except.ok (xs, rest) = result at w
  induction w generalizing xs rest with
  | done =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
    simp [work]
  | refused => cases eq
  | more frame ok tail ih =>
    rename_i result
    cases result with
    | error => cases eq
    | ok pair =>
      obtain ⟨ys, left⟩ := pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
      obtain ⟨order, bytes, rows, cost, total⟩ := ih rfl
      obtain ⟨bytes', rows', cost', total'⟩ := debit_exact ok
      simp only [work, List.map_cons, List.sum_cons, order, true_and, ← total']
      omega

public theorem replay_exists {ipc : Arrow.Limits} (role : delta = true ∨ ds ≠ [])
    (frames : ∀ d ∈ ds, ∃ size m, FrameAt ipc input d.offset size m) :
    ∃ result, Replay ipc input f delta i b ds result := by
  induction ds generalizing delta i b with
  | nil =>
    rcases role with rfl | bad
    · exact ⟨_, .done⟩
    · contradiction
  | cons d ds ih =>
    obtain ⟨size, m, frame⟩ := frames d (.head _)
    cases h : step ipc f delta i d size m b with
    | error e => exact ⟨_, .refused frame h⟩
    | ok next =>
      obtain ⟨_, tail⟩ := ih (i := i + 1) (b := next) (.inl rfl) (fun x hx => frames x (.tail _ hx))
      exact ⟨_, .more frame h tail⟩

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates
