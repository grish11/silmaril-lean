module

public import Silmaril.Languages.Starlark.Lists.BinarySubscript.Defs
import Silmaril.Languages.Starlark.Lists.StringIndex.Thms
import Silmaril.Languages.Starlark.Lists.StringSlice.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.BinarySubscript

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.BinarySubscript

theorem indexes_iff (state : State) (source : Array UInt8) (index : Value) (out : Outcome Value) :
    Indexes state source index out ↔ readIndex (.bytes source) index state = out := by
  constructor
  · intro run
    cases run with
    | invalid bounds | byte bounds =>
      simp only [readIndex, readBytesIndex, (StringIndex.bounds_iff ..).mp bounds]
      rfl
  · rintro rfl
    cases normalized : normalizeStringIndex source.size index with
    | error =>
      simp only [readIndex, readBytesIndex, normalized]
      exact .invalid ((StringIndex.bounds_iff ..).mpr normalized)
    | ok =>
      simp only [readIndex, readBytesIndex, normalized]
      exact .byte ((StringIndex.bounds_iff ..).mpr normalized)

theorem slices_iff (state : State) (source : Array UInt8) (start stop stride : Value) (out : Outcome Value) :
    Slices state source start stop stride out ↔ readSlice (.bytes source) start stop stride state = out := by
  constructor
  · intro run
    cases run with
    | invalid bounds => simp only [readSlice, readBytesSlice, (StringSlice.bounds_iff ..).mp bounds]; rfl
    | selected bounds selected =>
      simp only [readSlice, readBytesSlice, (StringSlice.bounds_iff ..).mp bounds, bind, Except.bind,
        (StringSlice.selects_iff ..).mp selected]
      rfl
  · rintro rfl
    cases normalized : normalizeStringSlice source.size start stop stride with
    | error =>
      simp only [readSlice, readBytesSlice, normalized]
      exact .invalid ((StringSlice.bounds_iff ..).mpr normalized)
    | ok =>
      simp only [readSlice, readBytesSlice, normalized]
      exact .selected ((StringSlice.bounds_iff ..).mpr normalized) ((StringSlice.selects_iff ..).mpr rfl)

private theorem selected_length {offsets candidates fields} (pick : StringSlice.Selects offsets candidates fields) :
    fields.length ≤ candidates.length := by
  induction pick <;> simp_all <;> omega

theorem slice_size_le {state source start stop stride payload final}
    (ran : Slices state source start stop stride (.ok (.bytes payload) final)) : payload.size ≤ source.size := by
  cases ran with
  | selected bounds picks =>
    have h := selected_length picks
    split at h <;> simpa using h

end Silmaril.Proofs.Languages.Starlark.Lists.BinarySubscript
