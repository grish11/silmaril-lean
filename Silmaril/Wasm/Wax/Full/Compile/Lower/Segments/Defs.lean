module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs

@[expose] public section

/-! # Data segment contents and derived memory sizes

`lower_data_elem`, `lower_data_init` and `derive_min_pages` of
`src/lib-conversion/to_wasm.ml`, with `Misc.dataval_byte_length` of
`src/lib-wasm/misc.ml`
([ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

A data segment's contents become text data elements:
* a byte string;
* a typed numeric run, whose values are kept as literal text;
* a run of `v128` constants.

A memory declared without limits gets a minimum that covers its active data segments
with literal offsets. That is the ceiling of the highest end of a segment divided by
the page size, and at least one page.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target

def vecShape : V128Shape → VecShape
  | .i8x16 => .i8x16 | .i16x8 => .i16x8 | .i32x4 => .i32x4 | .i64x2 => .i64x2
  | .f32x4 => .f32x4 | .f64x2 => .f64x2

/-- `lower_data_elem`. -/
def dataElem (remap : String → String) : DataElem → Text.DataValElem
  | .string b => .str ⟨b.toArray⟩
  | .run t vs => .numList (storageType remap t) (vs.map (·.desc))
  | .v128 vs => .v128List (vs.map fun v => ⟨vecShape v.desc.shape, v.desc.components⟩)

/-- The byte width of one value of a numeric run. -/
def storageBytes : StorageType → Nat
  | .packed .i8 => 1 | .packed .i16 => 2
  | .value .i32 | .value .f32 => 4
  | .value .i64 | .value .f64 => 8
  | .value .v128 => 16
  | .value _ => 8

/-- `dataval_byte_length`. -/
def dataBytes (init : List DataElem) : Nat :=
  init.foldl (fun n e => n + match e with
    | .string b => b.length
    | .run t vs => storageBytes t * vs.length
    | .v128 vs => 16 * vs.length) 0

/-- `derive_min_pages`: the pages needed by the active segments with literal offsets. -/
def deriveMinPages (pageSizeLog2 : Option Nat) (segs : List (Option String × List DataElem)) : Nat :=
  let page := 2 ^ pageSizeLog2.getD 16
  let extent := segs.foldl (fun acc (off, init) =>
    match off.bind Elab.Literal.int64? with
    | some o => max acc (o + dataBytes init)
    | none => acc) 0
  max 1 ((extent + page - 1) / page)

end Silmaril.Wasm.Wax.Full.Lower
