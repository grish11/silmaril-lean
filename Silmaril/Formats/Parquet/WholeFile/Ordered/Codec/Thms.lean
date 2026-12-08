module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Inclusion
import Silmaril.Formats.Parquet.WholeFile.Ordered.Thms

/-! The uncompressed ordered relation is the codec-0 instance of the per-chunk
codec relation. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

/-- Every uncompressed ordered observation is admitted with every chunk read
under codec 0. -/
theorem ordered_le : Ordered.valid ≤ valid :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.valid_le

/-- The fixed `[INT32, BYTE_ARRAY]` profile is included as well. -/
theorem fixed_le : WholeFile.valid ≤ valid := fun bytes table admitted =>
  ordered_le bytes table (Ordered.fixed_le bytes table admitted)

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
