module

public import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Defs

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

theorem gz_prefix : gz_state.defaultLayout.offset gz_state.field.x = 0 :=
  by decide +kernel

theorem gz_stream (s : gz_state) :
    (gz_state.reflectedFields gz_state.field.strm).get s = s.strm := rfl

theorem ct_data_free : PointerFree ct_data := by decide +kernel

theorem codes_free : PointerFree (Vector code 1444) := by decide +kernel

end Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64
