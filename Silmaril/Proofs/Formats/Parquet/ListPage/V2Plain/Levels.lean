module

public import Silmaril.Formats.Parquet.ListPage.V2Plain.Defs
import all Silmaril.Formats.Parquet.ListPage.Defs
import Silmaril.Formats.Parquet.ListPage.Thms
import Silmaril.Formats.Parquet.Hybrid.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet
open ListPage ListPage.V2Plain

private theorem read_slot (e : Event) : readEvent e.wire = .ok e := by
  cases e with
  | nullList | emptyList => rfl
  | first x | next x => cases x <;> simp [readEvent, eventFor, Event.wire]

private theorem read_slots (es : List Event) :
    ((repetitions es).zip ((definitions es).zip (es.map (·.wire.2.2)))).mapM readEvent = .ok es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.wire :: (repetitions es).zip ((definitions es).zip (es.map (·.wire.2.2)))).mapM readEvent = _
    rw [List.mapM_cons, read_slot]
    simp only [bind, Except.bind]
    rw [ih]
    rfl

private theorem mask (es : List Event) :
    (es.map (·.wire.2.2)).map Option.isSome = valueMask (definitions es) := by
  simp only [valueMask, definitions, List.map_map]
  apply List.map_congr_left
  intro e _
  cases e with
  | nullList | emptyList => rfl
  | first x | next x => cases x <;> rfl

public theorem sections {l : ListPage.Limits} {rep defn words : Bytes} {es : List Event}
    (w : Sections l.levels rep defn words es) :
    decodeSections l es.length rep defn words = .ok es := by
  have r := Hybrid.decode_ok_iff.mpr ⟨by decide, w.count, w.slots, w.repCap, w.reps⟩
  have d := Hybrid.decode_ok_iff.mpr ⟨by decide, w.count, w.slots, w.defCap, w.defs⟩
  have fill : FlatPage.reconstruct (valueMask (definitions es)) (present es) = .ok (es.map (·.wire.2.2)) :=
    FlatPage.reconstruct_ok_iff.mpr ⟨mask es, by simp [present, List.filterMap_map]⟩
  have count := (FlatPage.reconstruct_exists_iff _ _).mp ⟨_, fill⟩
  simp only [decodeSections, decodeSectionsUsing, r, d, readPlain, count, w.plain,
    Plain.decodeInt32_encodeInt32, fill, read_slots, Except.mapError, bind, Except.bind]

private theorem feed_tail (head : Option Int32) (xs rev : List (Option Int32)) (closed : List Row) :
    (State.mk (some (head, rev)) closed).feed (xs.map Event.next) =
      .ok ⟨some (head, xs.reverse ++ rev), closed⟩ := by
  induction xs generalizing rev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, ListPage.feed_next]
    simpa using ih (x :: rev)

private theorem feed_row (s : State) (r : Row) :
    ∃ t, s.feed (rowEvents r) = .ok t ∧ t.finish = s.finish ++ [r] := by
  cases r with
  | none => exact ⟨⟨none, none :: s.flush⟩, rfl, by simp [State.finish, State.flush]⟩
  | some xs =>
    cases xs with
    | nil => exact ⟨⟨none, some [] :: s.flush⟩, rfl, by simp [State.finish, State.flush]⟩
    | cons x xs =>
      refine ⟨⟨some (x, xs.reverse), s.flush⟩, ?_, by simp [State.finish, State.flush]⟩
      change (State.mk (some (x, [])) s.flush).feed (xs.map Event.next) = _
      simp [feed_tail]

public theorem feed_rows (s : State) (rows : List Row) :
    ∃ t, s.feed (rows.flatMap rowEvents) = .ok t ∧ t.finish = s.finish ++ rows := by
  induction rows generalizing s with
  | nil => exact ⟨s, rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨t, one, first⟩ := feed_row s r
    obtain ⟨u, more, rest⟩ := ih t
    exact ⟨u, by simp [ListPage.feed_append, one, Except.bind, more], by simp [rest, first]⟩

public theorem reconstruct_rows (rows : List Row) :
    reconstruct (rows.flatMap rowEvents) = .ok rows := by
  obtain ⟨t, h, eq⟩ := feed_rows State.empty rows
  simpa [eq, ListPage.finish_empty] using ListPage.reconstruct_of_feed h

end Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain
