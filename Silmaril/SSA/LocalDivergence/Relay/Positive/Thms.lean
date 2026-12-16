module

public import Silmaril.SSA.LocalDivergence.Relay.Positive.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Positive

/-!
# Source divergence in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

/-- The source diverges beside the silent environment. Each round forks
a linked worker and routes a new certificate back to the parent. -/
theorem source_divAt :
    Pool.DivAt engine sem still params (start (Tree.dagger source initial)) () () :=
  Proofs.Positive.source_divAt

end SSA.LocalDivergence.Relay
