module

public import Silmaril.Formats.Parquet.Hybrid.Defs
import all Silmaril.Proofs.Formats.Parquet.Hybrid.Header

public section

namespace Silmaril.Formats.Parquet.Hybrid

/-- A canonical ULEB prefix fitting the digit budget leaves any suffix untouched. -/
theorem readULEB_complete {fuel value : Nat} (positive : 0 < fuel)
    (bound : value < 128 ^ fuel) (rest : List UInt8) :
    readULEB fuel (uleb value ++ rest) = .ok (value, rest) :=
  Proofs.Formats.Parquet.Hybrid.readULEB_complete positive bound rest

end Silmaril.Formats.Parquet.Hybrid
