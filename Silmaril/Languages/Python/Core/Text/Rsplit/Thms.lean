module

public import Silmaril.Languages.Python.Core.Text.Rsplit.Defs
import Silmaril.Proofs.Languages.Python.Core.Text.Rsplit

public section
namespace Silmaril.Languages.Python.Core.Text.Rsplit

/-- Receiver-length fuel is sufficient for an unlimited split. -/
theorem collect_stable (separator : Text) (fuel extra : Nat) (source : Text) (suffix : List Text)
    (enough : source.points.length ≤ fuel) :
    collect separator (fuel + extra) source suffix = collect separator fuel source suffix :=
  Proofs.Languages.Python.Core.Text.Rsplit.collect_stable separator fuel extra source suffix enough

/-- At most one piece per split plus the unsplit prefix. -/
theorem collect_length (separator : Text) (fuel : Nat) (source : Text) (suffix : List Text) :
    (collect separator fuel source suffix).length ≤ fuel + suffix.length + 1 :=
  Proofs.Languages.Python.Core.Text.Rsplit.collect_length separator fuel source suffix

/-- The pieces reconstruct the original points in order, including empty
pieces and the unsplit prefix. -/
theorem collect_restore (separator : Text) (fuel : Nat) (source : Text) (suffix : List Text) :
    ∃ head tail, collect separator fuel source suffix = head :: tail ∧
      restore separator head.points tail = restore separator source.points suffix :=
  Proofs.Languages.Python.Core.Text.Rsplit.collect_restore separator fuel source suffix

end Silmaril.Languages.Python.Core.Text.Rsplit
