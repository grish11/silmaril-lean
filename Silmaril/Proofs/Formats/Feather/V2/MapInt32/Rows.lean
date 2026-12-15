module

public import Silmaril.Formats.Feather.V2.MapInt32.Defs
import Silmaril.Formats.Arrow.Body.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.MapInt32

open Silmaril.Formats.Arrow hiding Row readRows
open Silmaril.Formats.Arrow.ListInt32
open Silmaril.Formats.Feather.V2.MapInt32

variable {bits offsets body : KBytes} {l : Layout} {rows : List Row}

private theorem entry_iff {keys values : Body.ColumnBuffers} (i : Nat) (x : Entry) :
    readEntry bits keys values i = .ok x ↔ EntryAt bits keys values i x := by
  unfold EntryAt
  rw [← Body.readCell_iff, ← Body.readCell_iff]
  constructor
  · intro h
    unfold readEntry at h
    split at h <;> try contradiction
    rename_i valid
    cases k : Body.readCell keys i with
    | error e => simp [k, Except.mapError, bind, Except.bind] at h
    | ok key =>
      simp only [k, Except.mapError, bind, Except.bind] at h
      split at h <;> try contradiction
      cases v : Body.readCell values i with
      | error e => simp [v] at h
      | ok val =>
        simp only [v] at h
        split at h <;> try contradiction
        all_goals cases Except.ok.inj h; simp_all
  · rintro ⟨valid, key, val⟩
    simp only [readEntry, valid, ne_eq, not_true_eq_false, ↓reduceIte, key, val,
      Except.mapError, bind, Except.bind]
    cases x with | mk k v => cases v <;> rfl

private theorem slot_iff (xs : List Entry) (i : Nat) (row : Row) :
    select bits offsets xs.toArray i = .ok row ↔ Slot bits offsets xs i row := by
  constructor
  · intro h
    unfold select at h
    cases first : Body.offsetAt offsets i with
    | none => simp [first] at h
    | some lo =>
      cases last : Body.offsetAt offsets (i + 1) with
      | none => simp [first, last] at h
      | some hi =>
        simp only [first, last] at h
        split at h <;> try contradiction
        rename_i range
        obtain ⟨order, bound⟩ := not_not.mp range
        cases bit : Body.validAt bits i with
        | none => simp [bit] at h
        | some valid =>
          simp only [bit, pure, Except.pure] at h
          rw [Body.offsetAt_iff] at first last
          exact ⟨valid, lo, hi, bit, first.1, last.1, order, last.2, bound, by simpa using (Except.ok.inj h).symm⟩
  · rintro ⟨valid, lo, hi, bit, first, last, order, signed, bound, rfl⟩
    have left := (Body.offsetAt_iff ..).mpr ⟨first, order.trans_lt signed⟩
    have right := (Body.offsetAt_iff ..).mpr ⟨last, signed⟩
    simp [select, left, right, order, bound, bit, pure, Except.pure]

private theorem ordered {α : Type} {read : Nat → Except Stream.BatchError α} {wire : Nat → α → Prop}
    (point : ∀ i x, read i = .ok x ↔ wire i x) (is : List Nat) (out : List α) :
    is.mapM read = .ok out ↔ List.Forall₂ wire is out := by
  induction is generalizing out with
  | nil => cases out <;> simp [pure, Except.pure]
  | cons i is ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      cases first : read i with
      | error e => simp [first, bind, Except.bind] at h
      | ok x =>
        cases rest : is.mapM read with
        | error e => simp [first, rest, bind, Except.bind] at h
        | ok tail =>
          simp only [first, rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst out
          exact .cons ((point ..).mp first) ((ih tail).mp rest)
    · intro h
      cases h with
      | cons head tail => rw [(point ..).mpr head, (ih _).mpr tail]; rfl

public theorem rows_iff : readRows l body = .ok rows ↔ RowsAt l body rows := by
  constructor
  · intro h
    unfold readRows at h
    split at h <;> try contradiction
    rename_i fit
    cases pairs : (List.range l.entries.length).mapM
        (readEntry (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body)) with
    | error e => simp [pairs, bind, Except.bind] at h
    | ok xs =>
      simp only [pairs, bind, Except.bind] at h
      split at h <;> try contradiction
      rename_i values
      cases slots : (List.range l.parent.length).mapM
          (select (Body.sliceBuffer body l.parentBits) (Body.sliceBuffer body l.offsets) xs.toArray) with
      | error e => simp [slots] at h
      | ok rs =>
        simp only [slots] at h
        split at h <;> try contradiction
        rename_i nulls
        cases Except.ok.inj h
        exact ⟨not_not.mp fit, not_not.mp nulls, xs, not_not.mp values,
          (ordered entry_iff ..).mp pairs, (ordered (slot_iff xs) ..).mp slots⟩
  · rintro ⟨fit, nulls, xs, values, pairs, slots⟩
    simp [readRows, fit, nulls, values, (ordered entry_iff ..).mpr pairs,
      (ordered (slot_iff xs) ..).mpr slots, bind, Except.bind, pure, Except.pure]

public theorem spans (w : RowsAt l body rows) :
    rows.length = l.parent.length ∧
    4 * l.entries.length ≤ (Body.sliceBuffer body l.keyData).len ∧
    4 * l.entries.length ≤ (Body.sliceBuffer body l.valueData).len ∧
    ∃ xs : List Entry, xs.length = l.entries.length ∧
      List.Forall₂ (EntryAt (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body))
        (List.range xs.length) xs ∧
      List.Forall₂ (Slot (Body.sliceBuffer body l.parentBits) (Body.sliceBuffer body l.offsets) xs)
        (List.range rows.length) rows := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, keys, _, values, _⟩, _, xs, _, pairs, slots⟩ := w
  have height : rows.length = l.parent.length := by simpa using slots.length_eq.symm
  have count : xs.length = l.entries.length := by simpa using pairs.length_eq.symm
  exact ⟨height, keys, values, xs, count, by rwa [count], by rwa [height]⟩

public theorem words {i : Nat} {x : Entry}
    (w : EntryAt (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body) i x) :
    Body.validAt (Body.sliceBuffer body l.entryBits) i = some true ∧
    Body.validAt (Body.sliceBuffer body l.keyBits) i = some true ∧
    ∃ k v valid, (Body.sliceBuffer body l.keyData).readLE (4 * i) 4 = some k ∧
      (Body.sliceBuffer body l.valueData).readLE (4 * i) 4 = some v ∧
      Body.validAt (Body.sliceBuffer body l.valueBits) i = some valid ∧
      x = (Int32.ofNat k, if valid then some (Int32.ofNat v) else none) := by
  obtain ⟨entry, ⟨required, bit, k, kb, key⟩, valid, present, v, vb, value⟩ := w
  cases required <;> try contradiction
  refine ⟨entry, bit, k, v, valid, kb, vb, present, ?_⟩
  cases x with | mk a b => cases b <;> cases valid <;> simp_all

public theorem parent_slot {xs : List Entry} {i : Nat} {row : Row} (w : Slot bits offsets xs i row) :
    (row = none ↔ Body.validAt bits i = some false) ∧
    (row = some [] ↔ Body.validAt bits i = some true ∧
      offsets.readLE (4 * i) 4 = offsets.readLE (4 * (i + 1)) 4) := by
  obtain ⟨valid, lo, hi, bit, left, right, order, _, bound, rfl⟩ := w
  have empty : xs.extract lo hi = [] ↔ lo = hi := by
    rw [← List.length_eq_zero_iff]
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  cases valid <;> simp [bit, left, right, empty]

end Silmaril.Proofs.Formats.Feather.V2.MapInt32
