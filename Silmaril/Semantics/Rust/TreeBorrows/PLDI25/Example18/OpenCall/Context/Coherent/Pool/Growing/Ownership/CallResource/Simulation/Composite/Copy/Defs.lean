module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI

/-- Every selected item already contains the exact explicit entry that a successful
read would write. Tag presence is checked separately by the physical read. -/
def Materialized (p : Sparse.Place) (calls : List CallId) (tree : Sparse.Tree) : Prop :=
  ∀ item ∈ tree, ∀ off ∈ p.offsets, ∃ entry,
    item.entries off = some entry ∧
      item.readAt calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off = some entry

/-- The footprint contains only public observations at the existing projections. -/
def PublicRange (maps : Maps) (s : Sparse.State) (p : Sparse.Place) : Prop :=
  ∀ loc ∈ p.locations, ¬ (heapletProjection s.blocks.layout maps.tags maps.target).privateAt
    (callProjection s.blocks.layout maps.calls) loc

/-- The witness-independent permission cases admitted by stable read transport.
The directional alternatives with different permissions require a local read.
An inactive Reserved pair can also admit a foreign read. -/
inductive ReadEntry (rel : Relation) (liveProt : Bool) : LazyPermission → LazyPermission → Prop where
  | same (entry : LazyPermission) : ReadEntry rel liveProt entry entry
  | inactiveReserved (init : InitStatus) (a b : Bool) (dead : liveProt = false) :
      ReadEntry rel liveProt ⟨init, .reserved a⟩ ⟨init, .reserved b⟩
  | localDirectional (init : InitStatus) {a b : Permission}
      (isLocal : rel.isLocal = true) (related : ProtectedWrite.OneSidedSim liveProt a b) :
      ReadEntry rel liveProt ⟨init, a⟩ ⟨init, b⟩

/-- At the covered offsets, each matching tag has an explicit target entry
and falls in the stable read cases. Layout and tag presence come separately
from the world's directional block relation. -/
def ReadEntries (p : Sparse.Place) (calls : List CallId) (source target : Sparse.Tree) : Prop :=
  ∀ a ∈ source, ∀ b ∈ target, a.info.path = b.info.path → ∀ off ∈ p.offsets,
    ∃ physical, b.entries off = some physical ∧
      ReadEntry (accessRelation a.info.path (Sparse.tagPath (source.map Sparse.Item.info) p.tag))
        (protectorActive calls a.info.protector) (a.effective off) physical

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
local bi (IProp GF)

/-- Pointwise scalar resources in physical copy order. -/
def Results (tags publicCalls : GName) : Sparse.Value → Sparse.Value → IProp GF
  | [], [] => iprop(True)
  | t :: ts, s :: ss => iprop(PublicScalar.Related tags publicCalls t s ∗ Results tags publicCalls ts ss)
  | _, _ => iprop(False)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
