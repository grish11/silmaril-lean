module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Defs
import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream

open Silmaril.Formats
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary hiding emit Admitted
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
open Silmaril.Formats.Arrow.StreamWriter (Window eos)

variable {l : Limits} {fs : List Declaration} {input : KBytes} {t : Trace}

public theorem at_record {start stop i : Nat} {rs : List Record.Result} {r : Record.Result}
    (w : Chain l.arrow.ipc input fs start rs stop) (aligned : start % 8 = 0)
    (selected : rs[i]? = some r) :
    let pos := (rs.take i).foldl (fun _ b => b.next) start
    pos % 8 = 0 ∧ r.columns.map Record.Column.field = fs ∧
      ∃ ds body, Window (Record.frame r.rows r.columns ds body) input pos ∧
        body.wf = true ∧ Record.BodyWire body.toList r.rows 0 r.columns ds ∧
        Record.Bounds l.arrow.ipc r.rows r.columns.length body.len ∧
        r.next = pos + 8 + Record.metadataSize fs.length + body.len := by
  induction w generalizing i with
  | nil => simp at selected
  | @cons pos stop n cs ds body rs fields valid raw caps window more ih =>
    obtain ⟨_, _, size, pad⟩ := Record.frame_wire valid raw caps
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst r
      refine ⟨aligned, fields, ds, body, window, valid, raw, caps, ?_⟩
      simp only [List.take_zero, List.foldl_nil, size, ← fields, List.length_map, Nat.add_assoc]
    | succ i =>
      exact ih (by omega) selected

private theorem advance {o : Arrow.ObservationLimits} {pos stop : Nat} {rs : List Record.Result}
    (wf : input.wf = true) (chain : Chain o.ipc input fs pos rs stop) (aligned : pos % 8 = 0)
    (fuel used : Nat) (acc : List Record.Result) (count : rs.length ≤ fuel)
    (rows : used + (rs.map Record.Result.rows).sum ≤ o.totalRows)
    (cells : fs.length * (used + (rs.map Record.Result.rows).sum) ≤ o.totalCells) :
    stop % 8 = 0 ∧ drain o input fs fuel pos used acc =
      drain o input fs (fuel - rs.length) stop (used + (rs.map Record.Result.rows).sum)
        (rs.reverse ++ acc) := by
  induction chain generalizing fuel used acc with
  | nil => simp [aligned]
  | @cons pos stop n cs ds body rs fields valid raw caps window more ih =>
    obtain ⟨emitted, ok, _, pad⟩ := Record.frame_wire valid raw caps
    have env := window.readEnvelope_at aligned ok (Arrow.StreamWriter.emitFrame_exact emitted).2.2.1
    have observed := Record.read_frame_at valid raw caps wf aligned window
    rw [fields] at observed
    cases fuel with
    | zero => simp at count
    | succ k =>
      let next := pos + (Record.frame n cs ds body).len
      let b : Record.Result := ⟨n, cs, next⟩
      simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at rows cells
      have budget : Arrow.Body.checkBudget o fs.length (used + n) = .ok () := by
        have le := Nat.le_add_right (used + n) (rs.map Record.Result.rows).sum
        simp [Arrow.Body.checkBudget, Nat.not_lt.mpr (Nat.le_trans le rows),
          Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_left fs.length le) cells)]
      obtain ⟨last, run⟩ := ih (by omega) k (used + n) (b :: acc) (by simpa using count) rows cells
      refine ⟨last, ?_⟩
      rw [drain]
      simp only [env, bind, Except.bind, observed, budget, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.map_cons, List.sum_cons, ← Nat.add_assoc, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact run

public theorem after_prefix (p : Prefix l input t) :
    t.eosOffset % 8 = 0 ∧ read l input =
      ((drain l.arrow input t.fields (l.arrow.ipc.batches - t.records.length) t.eosOffset
        (t.records.map Record.Result.rows).sum t.records.reverse).map
        (fun (rs, stop) => Trace.mk t.fields t.schemaEnd rs stop)).mapError Failure.ipc := by
  have decl := read_schema_at p.schema p.valid p.head
  have aligned : t.schemaEnd % 8 = 0 := by
    rw [p.start]
    unfold schemaEnd
    have := (metadata_extent t.fields).2.2.2
    omega
  obtain ⟨last, run⟩ := advance p.valid p.chain aligned l.arrow.ipc.batches 0 []
    (by simpa using p.totals.batches) (by simpa using p.totals.rows) (by simpa using p.totals.cells)
  change readSchema _ _ = .ok (_, schemaEnd t.fields) at decl
  rw [← p.start] at decl
  refine ⟨last, ?_⟩
  simp only [Stream.read, Nat.not_lt.mpr p.totals.bytes, ↓reduceIte, decl, bind, Except.bind, run,
    Nat.zero_add, List.append_nil, pure, Except.pure, Except.map]

public theorem terminal (p : Prefix l input t) (marker : Window eos input t.eosOffset) :
    read l input = if t.eosOffset + 8 = input.len then .ok t
      else .error (.ipc (.malformed .trailingBytes)) := by
  obtain ⟨aligned, run⟩ := after_prefix p
  have endAt := marker.readEnvelope_at aligned (by decide) (Arrow.StreamWriter.read_eos l.arrow.ipc)
  rw [run, drain.eq_def]
  by_cases endPos : t.eosOffset + 8 = input.len <;>
    simp [endAt, endPos, bind, Except.bind, Except.mapError, Except.map]
  all_goals rfl

public theorem truncated (p : Prefix l input t) (short : input.len < t.eosOffset + 8) :
    read l input = .error (.ipc (.malformed .truncated)) := by
  obtain ⟨aligned, run⟩ := after_prefix p
  rw [run, drain.eq_def]
  simp [Arrow.readEnvelope, aligned, short, bind, Except.bind, Except.mapError, Except.map]

private theorem drain_limits (o : Arrow.ObservationLimits) {fuel pos used stop : Nat}
    {acc rs : List Record.Result}
    (count : fuel + acc.length ≤ o.ipc.batches) (sum : used = (acc.map Record.Result.rows).sum)
    (rows : used ≤ o.totalRows) (cells : fs.length * used ≤ o.totalCells)
    (ok : drain o input fs fuel pos used acc = .ok (rs, stop)) :
    rs.length ≤ o.ipc.batches ∧ (rs.map Record.Result.rows).sum ≤ o.totalRows ∧
      fs.length * (rs.map Record.Result.rows).sum ≤ o.totalCells ∧
      Arrow.readEnvelope o.ipc input stop = .ok .eos ∧ stop + 8 = input.len := by
  rw [drain.eq_def] at ok
  cases env : Arrow.readEnvelope o.ipc input pos with
  | error => simp [env, bind, Except.bind] at ok
  | ok envelope =>
    cases envelope with
    | eos =>
      by_cases last : pos + 8 = input.len
      · simp [env, last, bind, Except.bind, pure, Except.pure] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp only [List.length_reverse, List.map_reverse, List.sum_reverse, ← sum]
        exact ⟨by omega, rows, cells, env, last⟩
      · simp [env, last, bind, Except.bind] at ok
    | metadata size =>
      cases fuel with
      | zero => simp [env, bind, Except.bind] at ok
      | succ k =>
        cases record : Record.readRecord o.ipc fs input pos with
        | error => simp [env, record, bind, Except.bind] at ok
        | ok b =>
          cases budget : Arrow.Body.checkBudget o fs.length (used + b.rows) with
          | error => simp [env, record, budget, bind, Except.bind] at ok
          | ok u =>
            simp only [env, record, budget, bind, Except.bind] at ok
            unfold Arrow.Body.checkBudget at budget
            split at budget <;> try contradiction
            split at budget <;> try contradiction
            exact drain_limits o (by simp; omega) (by simp [sum, Nat.add_comm]) (by omega) (by omega) ok
termination_by fuel

public theorem read_limits (ok : read l input = .ok t) :
    Aggregate l t.fields.length (t.records.map Record.Result.rows) input.len ∧
      Arrow.readEnvelope l.arrow.ipc input t.eosOffset = .ok .eos ∧ t.eosOffset + 8 = input.len := by
  unfold Stream.read at ok
  split at ok <;> try contradiction
  rename_i size
  cases head : readSchema l.arrow.ipc input with
  | error => simp [head, bind, Except.bind, Except.mapError] at ok
  | ok v =>
    obtain ⟨fields, pos⟩ := v
    cases run : drain l.arrow input fields l.arrow.ipc.batches pos 0 [] with
    | error => simp [head, run, bind, Except.bind, Except.mapError] at ok
    | ok v =>
      obtain ⟨rs, stop⟩ := v
      simp [head, run, bind, Except.bind, pure, Except.pure, Except.mapError] at ok
      subst t
      obtain ⟨count, rows, cells, last⟩ := drain_limits (acc := []) (used := 0)
        (fuel := l.arrow.ipc.batches) l.arrow (by simp) rfl (by simp) (by simp) run
      exact ⟨⟨by simpa using count, rows, cells, by omega⟩, last⟩

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream
