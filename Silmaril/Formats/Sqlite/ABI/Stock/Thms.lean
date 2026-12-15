module

public import Silmaril.Formats.Sqlite.ABI.Thms

/-! # x86-64 SysV sizes, alignments and declaration-order offsets

The compiler probe compares the same layout computation to the pinned C sources.
-/

@[expose] public section
namespace Silmaril.SqliteABI

/-- Expected bytes for the stock build, in declaration order. -/
def Aggregate.stock : Aggregate → Nat × Nat × List Nat
  | .header .file => (8, 8, [0])
  | .header .ioMethods =>
    (152, 8, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144])
  | .header .vfs =>
    (168, 8, [0, 4, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160])
  | .header .memMethods => (64, 8, [0, 8, 16, 24, 32, 40, 48, 56])
  | .header .vtab => (24, 8, [0, 8, 16])
  | .header .indexInfo => (96, 8, [0, 8, 16, 24, 32, 40, 48, 56, 60, 64, 72, 80, 88])
  | .header .vtabCursor => (8, 8, [0])
  | .header .vtabModule =>
    (200, 8, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192])
  | .header .indexConstraint => (12, 4, [0, 4, 5, 8])
  | .header .indexOrderby => (8, 4, [0, 4])
  | .header .indexConstraintUsage => (8, 4, [0, 4])
  | .header .mutexMethods => (72, 8, [0, 8, 16, 24, 32, 40, 48, 56, 64])
  | .header .pcachePage => (16, 8, [0, 8])
  | .header .pcacheMethods2 => (104, 8, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96])
  | .header .pcacheMethods => (88, 8, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80])
  | .header .snapshot => (48, 1, [0])
  | .header .rtreeGeometry => (40, 8, [0, 8, 16, 24, 32])
  | .header .rtreeQueryInfo =>
    (112, 8, [0, 8, 16, 24, 32, 40, 48, 56, 60, 64, 72, 80, 88, 92, 96, 104])
  | .header .fts5ExtensionApi =>
    (192, 8, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184])
  | .header .fts5PhraseIter => (16, 8, [0, 8])
  | .header .fts5TokenizerV2 => (32, 8, [0, 8, 16, 24])
  | .header .fts5Tokenizer => (24, 8, [0, 8, 16])
  | .header .fts5Api => (48, 8, [0, 8, 16, 24, 32, 40])
  | .internal .value => (56, 8, [0, 8, 16, 20, 22, 23, 24, 32, 36, 40, 48])
  | .internal .context => (48, 8, [0, 8, 16, 24, 32, 36, 40, 41, 42, 48])
  | .internal .str => (32, 8, [0, 8, 16, 20, 24, 28, 29])
  | .internal .backup => (80, 8, [0, 8, 16, 24, 28, 32, 40, 48, 56, 60, 64, 68, 72])
  | .internal .funcDef => (72, 8, [0, 4, 8, 16, 24, 32, 40, 48, 56, 64])
  | .internal .vdbeOp => (24, 8, [0, 1, 2, 4, 8, 12, 16])
  | .internal .walIndexHdr => (48, 4, [0, 4, 8, 12, 13, 14, 16, 20, 24, 32, 40])
  | .internal .cellInfo => (24, 8, [0, 8, 16, 20, 22])
  | .internal .hiddenIndexInfo => (32, 8, [0, 8, 16, 20, 24, 32])
  | .union .memValue => (8, 8, [0, 0, 0, 0, 0])
  | .union .p4 => (8, 8, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | .union .funcLinks => (8, 8, [0, 0])

theorem Aggregate.sysv_layout (r : Aggregate) :
    let l := r.layout sysv
    (l.size, l.alignment, l.rows.map (·.span.start)) = r.stock := by
  cases r <;> rename_i s <;> cases s <;> decide +kernel

end Silmaril.SqliteABI
