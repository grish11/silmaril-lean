module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
import Silmaril.Formats.Feather.V2.MapInt32.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc

open Silmaril.Formats Feather.V2 Parquet MapFile.V2Plain MapFile.V2Plain.ToArrow.Ipc

variable {l : Caps} {s : KBytes} {name : String} {size pos stop : Nat} {bs : List MapInt32.Batch}

public theorem header (h : Header l s name size) :
    start l s = .ok (name, 8 + size) ∧ (s.slice 8 size).toList = (s.toList.drop 8).take size := by
  have env := (Arrow.readEnvelope_iff _ _ _ _ h.source).mpr h.envelope
  refine ⟨?_, Arrow.metadata_exact h.source env⟩
  simp [start, h.source, Nat.not_lt.mpr h.cap, env, MapInt32.schema_eq h.schema, field,
    h.named, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem more {n} (env : Arrow.readEnvelope l.record.ipc s pos = .ok (.metadata n)) (j : Nat) :
    terminal l s j pos = .ok false := by
  simp [terminal, env, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem one {b : MapInt32.Batch} (w : Record l s name pos b) (j parents children : Nat)
    (rows : parents + b.rows.length ≤ l.record.totalRows) (entries : children + b.entryCount ≤ l.record.totalChildren) :
    terminal l s j pos = .ok false ∧ MapInt32.readRecord l.record (field name) s parents children pos = .ok b := by
  obtain ⟨layout, ⟨frame⟩, body, n⟩ := w.payload
  refine ⟨more (MapInt32.frame_exact frame).1 j, (MapInt32.record_iff frame _ _ _ _).mpr ?_⟩
  refine ⟨(MapInt32.spans body).1 ▸ rows, n ▸ entries, body, ?_⟩
  rw [← w.offset, ← w.declared, ← n]

public theorem record_bounds {b : MapInt32.Batch} (w : Record l s name pos b) :
    b.metadataSize ≤ l.record.ipc.metadataBytes ∧ b.bodyLength ≤ l.record.ipc.bodyBytes ∧
      b.rows.length ≤ l.record.ipc.rows ∧ 4 ≤ l.record.ipc.fields ∧ pos < next b ∧ next b ≤ s.len := by
  obtain ⟨_, ⟨frame⟩, body, _⟩ := w.payload
  have cap : 4 ≤ min 4 l.record.ipc.fields := frame.metadata.nodeLimit
  have rows := frame.metadata.budget
  change _ ≤ l.record.ipc.rows at rows
  refine ⟨frame.envelope.2.2.2.2.2.2.2.1, frame.bound, (MapInt32.spans body).1.symm ▸ rows, by omega, ?_⟩
  unfold next
  rw [w.offset]
  exact ⟨by omega, frame.inside⟩

public theorem extent (w : Chain l s name pos stop bs) :
    stop = pos + (bs.map (fun b => 8 + b.metadataSize + b.bodyLength)).sum := by
  induction w with
  | nil => simp
  | cons h _ ih => simp [ih, next, h.offset, Nat.add_assoc]

public theorem record_at (w : Chain l s name pos stop bs) (j : Nat) (hj : j < bs.length) :
    Record l s name ((bs.take j).foldl (fun _ b => next b) pos) bs[j] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons h _ ih =>
    cases j with
    | zero => exact h
    | succ i => simpa using ih i (by simpa using hj)

private theorem walk (w : Chain l s name pos stop bs) (j parents children fuel : Nat)
    (rows : parents + height bs ≤ l.record.totalRows) (entries : children + count bs ≤ l.record.totalChildren) :
    records l s name j pos parents children (bs.length + fuel) =
      (records l s name (j + bs.length) stop (parents + height bs) (children + count bs) fuel).map (bs ++ ·) := by
  induction w generalizing j parents children with
  | nil =>
    simp only [height, count, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add, Nat.add_zero]
    cases records l s name j _ parents children fuel <;> rfl
  | @cons pos b stop rest here _ ih =>
    change parents + (b.rows.length + height rest) ≤ _ at rows
    change children + (b.entryCount + count rest) ≤ _ at entries
    obtain ⟨env, rec_⟩ := one here j parents children (by omega) (by omega)
    have tail := ih (j + 1) (parents + b.rows.length) (children + b.entryCount) (by omega) (by omega)
    rw [List.length_cons, Nat.succ_add, records]
    simp only [env, bind, Except.bind, Bool.false_eq_true, ↓reduceIte, rec_, Except.mapError, tail,
      show height (b :: rest) = b.rows.length + height rest from rfl,
      show count (b :: rest) = b.entryCount + count rest from rfl, ← Nat.add_assoc, Nat.add_right_comm j 1]
    cases records l s name (j + rest.length + 1) stop (parents + b.rows.length + height rest)
      (children + b.entryCount + count rest) fuel <;> rfl

public theorem continuation (w : Prefix l s name size stop bs) :
    physical l s = (records l s name bs.length stop (height bs) (count bs)
      (l.record.ipc.batches - bs.length)).map (fun more => (name, bs ++ more)) := by
  have all := walk w.chain 0 0 0 (l.record.ipc.batches - bs.length)
    (by simpa using w.parents) (by simpa using w.children)
  simp only [Nat.add_sub_of_le w.batches, Nat.zero_add] at all
  simp only [physical, (header w.header).1, bind, Except.bind, all]
  cases records l s name bs.length stop (height bs) (count bs) (l.record.ipc.batches - bs.length) <;> rfl

public theorem physical_eq (w : Wire l s name size stop bs) : physical l s = .ok (name, bs) := by
  have env := (Arrow.readEnvelope_iff _ _ _ _ w.header.source).mpr w.eos
  have done : terminal l s bs.length stop = .ok true := by
    simp [terminal, env, w.exactEnd, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [continuation w.toPrefix]
  cases l.record.ipc.batches - bs.length <;> simp [records, done, bind, Except.bind, pure, Except.pure, Except.map]

public theorem read_eq (w : Wire l s name size stop bs) :
    read l s = if ok : ToArrow.Admitted (groups bs) then .ok ⟨name, groups bs, ok⟩ else .error .duplicate := by
  simp only [ToArrow.Ipc.read, physical_eq w, bind, Except.bind]
  rfl

public theorem agreement (w : Wire l s name size stop bs) {caps : Limits} {r : Root}
    (f : File caps r) (bound : f.toOrigin.admitted) (sameName : name = f.names.outer)
    (sameCuts : groups bs = f.parts) (ok : ToArrow.Admitted f.parts) :
    (read l s).map Logical.events = .ok (ToArrow.read r caps f.bytes) := by
  rw [read_eq w, sameName, sameCuts, dite_eq_left ok, (ToArrow.eos f bound ok).1]
  rfl

public theorem profile_refusal (wf : s.wf = true) (bound : s.len ≤ l.maxBytes)
    (env : Arrow.EnvelopeWire l.record.ipc s.toList 0 (.metadata size)) {f : MapInt32.Field}
    (schemaBytes : MapInt32.SchemaBytes l.record.ipc (s.slice 8 size) f)
    (bad : f.name = "" ∨ f ≠ field f.name) : read l s = .error .profile := by
  have envelope := (Arrow.readEnvelope_iff _ _ _ _ wf).mpr env
  simp [ToArrow.Ipc.read, physical, start, wf, Nat.not_lt.mpr bound, envelope,
    MapInt32.schema_eq schemaBytes, bad, Except.mapError, bind, Except.bind]
  rfl

private theorem failed (w : Prefix l s name size stop bs) {e : Error}
    (failure : records l s name bs.length stop (height bs) (count bs)
      (l.record.ipc.batches - bs.length) = .error e) : read l s = .error e := by
  rw [ToArrow.Ipc.read, continuation w, failure]
  rfl

private theorem terminal_error (w : Prefix l s name size stop bs) {e : Error}
    (bad : terminal l s bs.length stop = .error e) : read l s = .error e := by
  apply failed w
  cases l.record.ipc.batches - bs.length <;> simp [records, bad, bind, Except.bind]

public theorem truncated (w : Prefix l s name size stop bs) (aligned : stop % 8 = 0)
    (short : s.len < stop + 8) : read l s = .error (.record bs.length stop (.envelope (.malformed .truncated))) := by
  apply terminal_error w
  simp [terminal, Arrow.readEnvelope, aligned, short, Except.mapError, bind, Except.bind]

public theorem trailing (w : Prefix l s name size stop bs)
    (eos : Arrow.EnvelopeWire l.record.ipc s.toList stop .eos) (extra : stop + 8 < s.len) :
    read l s = .error (.record bs.length stop .trailingBytes) := by
  apply terminal_error w
  have env := (Arrow.readEnvelope_iff _ _ _ _ w.header.source).mpr eos
  simp [terminal, env, Nat.ne_of_lt extra, Except.mapError, bind, Except.bind]
  rfl

public theorem exhausted (w : Prefix l s name size stop bs) (limit : l.record.ipc.batches = bs.length)
    {n : Nat} (env : Arrow.EnvelopeWire l.record.ipc s.toList stop (.metadata n)) :
    read l s = .error (.record bs.length stop .batchLimit) := by
  apply failed w
  have no := more ((Arrow.readEnvelope_iff _ _ _ _ w.header.source).mpr env) bs.length
  simp [limit, records, no, bind, Except.bind]
  rfl

public theorem bad_record (w : Prefix l s name size stop bs) (room : bs.length < l.record.ipc.batches)
    {n len : Nat} {layout : MapInt32.Layout} (frame : MapInt32.FrameAt l.record s stop n len layout)
    (bad : l.record.totalRows < height bs + layout.parent.length ∨
      l.record.totalChildren < count bs + layout.entries.length ∨
      ¬ ∃ rows, MapInt32.RowsAt layout (s.slice (stop + 8 + n) len) rows) :
    ∃ cause, read l s = .error (.record bs.length stop cause) := by
  cases result : MapInt32.readRecord l.record (field name) s (height bs) (count bs) stop with
  | ok b =>
    obtain ⟨rows, entries, body, _⟩ := (MapInt32.record_iff frame _ _ _ _).mp result
    rcases bad with short | short | impossible
    · omega
    · omega
    · exact (impossible ⟨_, body⟩).elim
  | error e =>
    refine ⟨e, failed w ?_⟩
    have no := more (MapInt32.frame_exact frame).1 bs.length
    rw [show l.record.ipc.batches - bs.length = (l.record.ipc.batches - bs.length - 1) + 1 by omega, records]
    simp [no, result, Except.mapError, bind, Except.bind]

private theorem present {opt : Option String} {str : String} (h : opt.getD "" = str) (ne : str ≠ "") :
    opt = some str := by
  cases opt with
  | none => exact (ne h.symm).elim
  | some x => exact congrArg some h

public theorem labels (w : MapInt32.FieldAt s pos (field name)) (named : name ≠ "") :
    w.parent.label = some name ∧ w.entries.label = some "entries" ∧
      w.key.name = some "key" ∧ w.value.name = some "value" :=
  ⟨present w.parent.nameEq named, present w.entries.nameEq (by decide),
    present w.key.nameEq (by decide), present w.value.nameEq (by decide)⟩

public theorem cuts (ok : ToArrow.Admitted (groups bs)) :
    (ToArrow.batches name (groups bs) ok).map (·.rowCount) = bs.map (·.rows.length) := by
  have h := congrArg (List.map Arrow.RecursiveSchema.Batch.Rows.Observation.rowCount)
    (ToArrow.erase_groups name (groups bs) ok)
  simpa [List.map_map, Function.comp_def, Arrow.RecursiveSchema.Stream.Events.eraseBatchWith,
    ToArrow.observation, groups] using h

public theorem short_input (wf : s.wf = true) (short : l.maxBytes < s.len) :
    read l s = .error .byteLimit := by
  simp [ToArrow.Ipc.read, physical, start, wf, short, bind, Except.bind]
  rfl

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc
