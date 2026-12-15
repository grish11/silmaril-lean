module

public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Thms

@[expose] public section

namespace Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Examples

/-- Synthetic IPC inputs. The optional words are the two original
three-slot Parquet groups. The required column includes a signaling NaN. -/
def optional (later : Bool) : Words :=
  ⟨⟨"f", true⟩, [some (if later then 0xffc54321 else 0x80000000), none, some (if later then 0 else 0x7fc12345)]⟩

def required : Words := ⟨⟨"r", false⟩, [some 0x7f812345, some 0x80000000, some 0]⟩

def columns (later : Bool) := [required, optional later]

def limits : ObservationLimits := ⟨⟨200, 48, 2, 3, 1⟩, 3, 6⟩

theorem sizes (later : Bool) :
    schemaSize ((columns later).map Words.field) = 192 ∧ 2 * extent 3 = 48 := by
  cases later <;> decide +kernel

theorem declaration (later : Bool) : SchemaBounds limits.ipc ((columns later).map Words.field) := by
  constructor <;> cases later <;> decide +kernel

theorem shape (later : Bool) : Shape 3 (columns later) := by
  simp [Shape, columns, required, optional]

theorem bounds : RecordBounds limits 2 3 := by constructor <;> decide

/-- Both inputs individually recover the complete three-row record and EOS. -/
theorem exact_words (later : Bool) :
    let rows := 3
    let cs := columns later
    let l := limits
    let fs := cs.map Words.field
    let wire := header fs ++ (frame rows cs ++ StreamWriter.eos)
    emitSchema l.ipc fs = .ok (header fs) ∧
    ∃ b : Binding l.ipc wire, bindSchema l.ipc wire = .ok b ∧ b.fields = fs ∧
      emitRecord l b rows cs = .ok (frame rows cs) ∧
      ∃ f, Stream.readBatches l.ipc wire (b.fields.map carrier) l.ipc.batches b.next [] = .ok [f] ∧
        f.metadata.rowCount = rows ∧ decode l b f = .ok (observe rows cs) :=
  one_record (declaration later) (shape later) bounds (by decide)

/-- The padded schema needs all 192 metadata bytes. -/
theorem short_schema (later : Bool) :
    emitSchema {limits.ipc with metadataBytes := 191} ((columns later).map Words.field) =
      .error (.limit .metadataBytes) := by
  unfold emitSchema
  rw [(sizes later).1]
  rfl

/-- One byte below the padded body limit the physical check refuses the record. -/
theorem short_body (later : Bool) :
    Writer.checkInput {limits with ipc.bodyBytes := 47} (batch 3 (columns later)) =
      .error (.limit .bodyBytes) := by
  cases later <;> rfl

/-- Identical dimensions and budgets cannot admit a null in the required field. -/
theorem required_null :
    Writer.checkInput limits (batch 3 [{required with slots := (optional false).slots}, optional false]) =
      .error (.malformed .batchLayout) := rfl

end Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Examples
