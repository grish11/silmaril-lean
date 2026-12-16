module

import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Thms

open Silmaril Silmaril.Formats.Compression.Zlib.Native
open Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

example : PointerWidth target UInt64 := inferInstance
example : PointerIn target z_streamp := inferInstance
example : PointerIn target gz_statep := inferInstance
example : PointerIn target alloc_func := inferInstance
example : PointerIn target compress_func := inferInstance
example : PointerMeta.FullIn target inflate_state ScalarABI.CScalar := inferInstance
