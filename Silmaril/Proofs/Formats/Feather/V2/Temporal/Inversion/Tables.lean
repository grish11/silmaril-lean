module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Invert IPC metadata accessors into the existing FlatBuffers byte laws.
Private parser state stays inside the proof modules. -/

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Temporal.Metadata

private def layout (t : Table) : FBTable := ⟨t.start, t.stop, t.vtable, t.slots⟩

variable {s : KBytes} {t : Table} {i pos width n : Nat}

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem checked {b : Bool} (h : check b = .ok ()) : b = true := by
  cases b <;> simp_all [check]

private theorem required {α : Type} {x : Option α} {a : α} (h : require x = .ok a) :
    x = some a := by
  cases x <;> simp_all [require]

private theorem word (h : uint s pos width = .ok n) : s.readLE pos width = some n :=
  required h

private theorem long (h : natural64 s pos = .ok n) : LongAt s pos n := by
  obtain ⟨_, val, h⟩ := bind_ok h
  obtain ⟨⟨⟩, bound, h⟩ := bind_ok h
  cases Except.ok.inj h
  exact ⟨word val, of_decide_eq_true (checked bound)⟩

-- The IPC target helper alone does not bound the destination. Its callers
-- either validate a table or read a vector/string length at the destination.
private theorem forward (h : target s i = .ok pos) (inside : pos < s.len) : UOffset s i pos := by
  obtain ⟨d, val, h⟩ := bind_ok h
  obtain ⟨⟨⟩, bounds, h⟩ := bind_ok h
  cases Except.ok.inj h
  have size : 4 ≤ d ∧ d < 2^31 := by simpa using checked bounds
  exact ⟨by simpa using word val, by omega, by omega, inside⟩

private theorem table_at (read : table s pos = .ok t) :
    t.start = pos ∧ TableAt s (layout t) := by
  obtain ⟨⟨⟩, start, h⟩ := bind_ok read
  obtain ⟨delta, val, h⟩ := bind_ok h
  let v := if delta < 2^31 then pos - delta else pos + (2^32 - delta)
  obtain ⟨⟨⟩, vt, h⟩ := bind_ok h
  obtain ⟨vs, vword, h⟩ := bind_ok h
  obtain ⟨os, oword, h⟩ := bind_ok h
  obtain ⟨⟨⟩, vb, h⟩ := bind_ok h
  obtain ⟨⟨⟩, ob, h⟩ := bind_ok h
  obtain ⟨⟨⟩, sep, h⟩ := bind_ok h
  have sa : 4 ≤ pos ∧ pos % 4 = 0 := by simpa using checked start
  have va : 4 ≤ v ∧ v % 2 = 0 := by simpa [v] using checked vt
  have vsz : 4 ≤ vs ∧ vs % 2 = 0 ∧ v + vs ≤ s.len := by simpa [v, and_assoc] using checked vb
  have osz : 4 ≤ os ∧ pos + os ≤ s.len := by simpa using checked ob
  have apart : v + vs ≤ pos ∨ pos + os ≤ v := by simpa [v] using checked sep
  -- Disjointness excludes zero displacement. The lower bound on v excludes
  -- truncated subtraction in the backward-reference branch.
  have displacement : delta ≠ 0 ∧ (v : Int) = pos - signedValue 4 delta := by
    change delta ≠ 0 ∧ (v : Int) = pos - (if delta < 2^31 then (delta : Int) else (delta : Int) - 2^32)
    by_cases small : delta < 2^31 <;> simp only [v, small, ite_true, ite_false] at va apart ⊢ <;> omega
  have slots : 4 + 2 * ((vs - 4) / 2) = vs := by omega
  cases Except.ok.inj h
  refine ⟨rfl, sa, ⟨delta, word val, displacement⟩, va, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [layout, slots] using word vword
  · simpa only [layout, slots] using vsz.2.2
  · simpa only [layout, Nat.add_sub_cancel_left] using word oword
  · exact ⟨Nat.add_le_add_left osz.1 _, osz.2⟩
  · simpa only [layout, slots] using apart

private theorem table_inside (h : TableAt s (layout t)) : t.start < s.len := by
  have := h.objectBounds
  change t.start + 4 ≤ t.stop ∧ t.stop ≤ s.len at this
  omega

private theorem shape (h : tableShape t n = .ok ()) : (layout t).slots ≤ n := by
  simpa [tableShape, layout] using h

private theorem at_slot {p : Option Nat} (h : slot s t i width = .ok p) :
    SlotAt s (layout t) i width p := by
  unfold slot at h
  split at h
  · cases Except.ok.inj h
    exact .absent (.inl ⟨by assumption, rfl⟩)
  · rename_i inside
    obtain ⟨d, val, h⟩ := bind_ok h
    have entry : SlotEntry s (layout t) i d := .inr ⟨Nat.lt_of_not_ge inside, word val⟩
    split at h
    · rename_i zero
      cases Except.ok.inj h
      exact .absent ((beq_iff_eq.mp zero) ▸ entry)
    · obtain ⟨⟨⟩, bounds, h⟩ := bind_ok h
      cases Except.ok.inj h
      have ok : 4 ≤ d ∧ (t.start + d) % width = 0 ∧ t.start + d + width ≤ t.stop := by
        simpa [and_assoc] using checked bounds
      exact .present entry ok.1 ok.2.1 ok.2.2

private theorem stored (slotRead : slot s t i width = .ok (some pos))
    (value : uint s pos width = .ok n) : ScalarField s (layout t) i width n := by
  have eq := word value
  unfold KBytes.readLE at eq
  split at eq <;> try contradiction
  cases Option.some.inj eq
  exact .stored (at_slot slotRead)

private theorem number (h : scalar s t i width = .ok n) : ScalarField s (layout t) i width n := by
  obtain ⟨whereAt, slotRead, h⟩ := bind_ok h
  cases whereAt with
  | none => cases Except.ok.inj h; exact .default (at_slot slotRead)
  | some p => exact stored slotRead h

private theorem missing (h : reference s t i = .ok none) : FieldAbsent s (layout t) i := by
  obtain ⟨p, loc, h⟩ := bind_ok h
  cases p with
  | none => exact at_slot loc
  | some addr => cases eq : target s addr <;> simp [Option.mapM, eq] at h

private theorem link (h : reference s t i = .ok (some pos)) (inside : pos < s.len) :
    RefField s (layout t) i (some pos) := by
  obtain ⟨p, loc, h⟩ := bind_ok h
  cases p with
  | none => cases Except.ok.inj h
  | some addr =>
    cases eq : target s addr <;> simp [Option.mapM, eq] at h
    subst pos
    exact .present (at_slot loc) (forward eq inside)

private theorem no_table {reason : Unsupported} (h : noTable s t i reason = .ok ()) :
    FieldAbsent s (layout t) i := by
  obtain ⟨p, ref, h⟩ := bind_ok h
  cases p with
  | none => exact missing ref
  | some addr => obtain ⟨_, _, bad⟩ := bind_ok h; contradiction

private theorem elements {stride align first count : Nat} (h : vector s t i stride align = .ok (first, count)) :
    VectorAt s (layout t) i stride align first count := by
  obtain ⟨p, ref, h⟩ := bind_ok h
  cases p with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨.absent (.absent (missing ref)), .inl rfl⟩
  | some addr =>
    obtain ⟨n, size, h⟩ := bind_ok h
    obtain ⟨⟨⟩, bounds, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have ok : addr % 4 = 0 ∧ (n = 0 ∨ (addr + 4) % align = 0) ∧
        addr + 4 + n * stride ≤ s.len := by simpa [and_assoc] using checked bounds
    exact ⟨.present (link ref (by omega)) ok.1 (word size) ok.2.2, ok.2.1⟩

private theorem empty {stride align : Nat} {reason : Unsupported}
    (h : emptyVector s t i stride align reason = .ok ()) : EmptyVector s (layout t) i stride := by
  obtain ⟨⟨first, count⟩, vec, h⟩ := bind_ok h
  have zero : count = 0 := by by_contra ne; simp [ne] at h
  subst count
  exact ⟨first, (elements vec).1⟩

private theorem mapped {α : Type} {f : Nat → Except Error α} {is : List Nat} {xs : List α}
    (h : is.mapM f = .ok xs) : List.Forall₂ (fun i x => f i = .ok x) is xs := by
  induction is generalizing xs with
  | nil => cases Except.ok.inj h; exact .nil
  | cons i is ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, first, h⟩ := bind_ok h
    obtain ⟨_, tail, h⟩ := bind_ok h
    cases Except.ok.inj h
    exact .cons first (ih tail)

private theorem message {limits : Limits} {tag len : Nat}
    (h : messageParts limits s = .ok (tag, t, len)) :
    ∃ w : MessageAt limits s tag len, w.payload = layout t := by
  unfold messageParts at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i wf
  split at h <;> try contradiction
  rename_i cap
  obtain ⟨_, root, h⟩ := bind_ok h
  obtain ⟨value, atRoot, h⟩ := bind_ok h
  obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
  obtain ⟨v, version, h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i v5
  obtain ⟨_, kind, h⟩ := bind_ok h
  obtain ⟨⟨⟩, _, h⟩ := bind_ok h
  obtain ⟨_, ref, h⟩ := bind_ok h
  obtain ⟨_, addr, h⟩ := bind_ok h
  obtain ⟨_, payload, h⟩ := bind_ok h
  obtain ⟨_, body, h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i signed
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  cases Except.ok.inj h
  obtain ⟨rfl, head⟩ := table_at atRoot
  obtain ⟨rfl, child⟩ := table_at payload
  rw [required addr] at ref
  rw [not_not.mp v5] at version
  exact ⟨⟨layout value, layout t,
    ⟨by simpa using wf, by omega, forward root (table_inside head), head, shape slots,
      number version, empty custom⟩,
    number kind, link ref (table_inside child), child, number body, by omega⟩, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion
