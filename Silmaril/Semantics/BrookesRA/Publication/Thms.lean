module

public import Silmaril.Semantics.BrookesRA.Publication.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Publication.Basic

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Publication

open Classical
attribute [local instance] byte_countable
variable {M : Model}

theorem initial : Initial zero start :=
  Proofs.initial

theorem permitted (v : UInt8) : Release zero start (release v) :=
  Proofs.permitted v

theorem writer_hits (m : M.hasConcrete) (v : UInt8) :
    Hits (writer M v ()) zero start one (finish v) () :=
  Proofs.writer_hits m v

theorem reader_hits (m : M.hasConcrete) {μ : Memory Unit UInt8} {a : View Unit}
    {n : Message Unit UInt8} (w : WellFormed μ) (ha : down a μ)
    (hn : n ∈ μ) (visible : a n.loc ≤ n.time) :
    Hits (reader M ()) a μ (join a n.view) μ n.val :=
  Proofs.reader_hits m w ha hn visible

/-- After the release the reader can acquire the new byte. -/
theorem published (m : M.hasConcrete) (v : UInt8) :
    Hits (race M v ()) zero start one (finish v) ((), v) :=
  Proofs.published m v

/-- With the same schedule the reader may still see the initial byte.
Joining the fork preserves the writer's later pointer. -/
theorem stale (m : M.hasConcrete) (v : UInt8) :
    Hits (race M v ()) zero start one (finish v) ((), 0) :=
  Proofs.stale m v

end Silmaril.Semantics.BrookesRA.Publication
