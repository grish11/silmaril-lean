# Deriving the public range of a Sparse copy

`Copy.public_range_of_read` derives `PublicRange` from the actual
successful target borrow read, the accessing tag's authoritative
public kind, and the existing target view interpretation. It rules
out each represented kind that can contribute a projected private
heaplet.

- The successful borrow read identifies a present accessing tag.
  A represented local view has singleton-root control, so its
  numeric tag must be the accessing tag. The authoritative public
  kind rules out that local kind.
- A represented Active view supplies an initialized Active item, a
  physically live protector, and `WriteShape`. A foreign read at
  that item would produce initialized Disabled and fail the
  protector guard. The same path forces the same numeric tag,
  again ruled out by the public kind. For a strict descendant, the
  selected tree's `HasImmediateChildren` premise supplies an
  immediate child on the access path. The Active view's shape
  makes that child Disabled, so its local read fails.

The second case applies to any represented Active view on the
range. In Lean the stronger physical liveness premise is already
part of `TagView.Mixed.ActiveControl`. Thus the proof does not need
to invert the path-based call projection or strengthen the definition
of `privateAt`. A projected Active private witness still carries
its represented Active view and owner in the usual way. The
theorem uses only the view part once it has that witness.

The immediate-child witness is an explicit invariant of the old
selected allocation. Metadata that only identifies the final
numeric tag would allow layouts that skip an intermediate child.
The frozen proof obtains the witness from well-formed ancestry.
This is the same local shape used by the Sparse protected write
rules. Neither a complete state-WF proof nor a post-interpretation
is a premise of the exclusion theorem.

`Copy.match_freezing_public` checks authoritative kind agreement
using the persistent public tag fragment from the Iris pointer
relation. It derives the range classification and restores
`WithPublicHeap` at the physical successors through the existing
freezing matcher. `ReadViewSupport` retains the orthogonal
touched-view restoration conditions from #7376. Reserved views
stay outside the range, and represented read offsets use the
local Active-implies-initialized condition. The other copy
premises include independent source reducibility and the admitted
directional `UpdatingEntries`.

The checked `Copy.Example.copy_freezes_child` reads offsets zero
and one while freezing the target child at offset zero. It
preserves the represented public control at offsets one and
two and the public observation at block two. Block three holds a
represented private local root. Its target byte is 55 and its
source byte is 66. The proof retains the full local tag fragment
and both full heap-view fragments and extracts local-root control
on both copies' successors from the restored interpretation.

## Frozen anchors

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/loc_controlled_laws.v:1186–1215` opens the
  represented witness and its control under a successful access,
  heap and call-set agreement, old WF, location in range, and
  the authoritative public accessing tag. The Active branch
  opens the frozen call-set interpretation to get a live physical
  protector. Lines 1216–1265 use initialized Active, physical
  rejection on a foreign access, and the immediate-path witness
  for a descendant access.
- `tree_borrows/step_laws/steps_read_write_simple.v:193–213`
  applies that exclusion at each actual target heap lookup to
  obtain the resource-valued public byte assertion and the
  actual related scalar results.

General private tag control, full state WF, writes, EndCall,
full `state_interp`, and adequacy remain separate obligations.
