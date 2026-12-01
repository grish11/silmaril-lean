module

public import Silmaril.Prelude.Bytes.Literal.Defs
import Silmaril.Proofs.Prelude.Bytes.Literal.Basic

public section

namespace Silmaril.KBytes.Literal

/-- A successful window has the requested bounds, valid caches and exactly the selected bytes. -/
theorem window?_spec {source : Literal} {start stop : Nat} {result : KBytes}
    (h : source.window? start stop = some result) :
    start ≤ stop ∧ stop ≤ source.bytes.len ∧ result.wf = true ∧
      result.len = stop - start ∧ result.toList = (source.bytes.toList.drop start).take (stop - start) :=
  Proofs.Prelude.Bytes.Literal.window_spec h

end Silmaril.KBytes.Literal
