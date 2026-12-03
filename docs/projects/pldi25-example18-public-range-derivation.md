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

## Physical well-formedness after copy

`Source.copy_preserves_wf` takes input `Source.StateWF` and an
actual successful `Sparse.State.copy`. Its conclusion includes
every field of `Source.StateWF` at that successor. It also
covers zero-size copies, whose physical state is unchanged.

- `Sparse.State.copy_preserves_valid` supplies byte/block
  domain agreement, finite support, unique tags and realized
  ancestry, tag and call freshness, valid defaults, explicit
  lazy-permission well-formedness, and permission reachability.
  `Source.effective_wf` also covers absent entries because the
  default cannot be Active.
- The successful heap scan proves every touched root byte is
  allocated. The input root invariant therefore supplies an
  explicit initialized Active entry. Realized ancestry makes
  the root read local, so that entry survives. Unselected
  blocks and uncovered entries are unchanged.
- An initialized child either was initialized already or was
  read locally. In the latter case its ancestors are local too
  and initialize. An Active successor was already Active and
  was read locally, so the old Active parent remains Active.
- Reads of valid entries never introduce Disabled. If a child
  first becomes initialized by a local read, the same access is
  local to its parent and cannot succeed at a Disabled parent.
- If the second cousin remains Active, it was read locally.
  The first cousin must have been read from the foreign side,
  since two prefixes of the access path are comparable. For a
  foreign read the successor's Active-or-protected-initialized
  condition implies the old one, including the case where an
  old Active entry freezes.

`Copy.match_freezing_public_wf` uses this rule for the actual
target successor and transports source WF by the established
source-state equality. Target WF supplies both the initialized
clause of `ReadViewSupport` and the immediate-child witnesses for
private-range exclusion. The Reserved case below discharges the
remaining view exclusion from the directional matching premises.
Source reducibility, `Materialized` and `UpdatingEntries` remain
premises of directional matching.
The physical WF lemma itself is independent of those premises.

The existing freezing client now checks both pre-states and
returns both post-state WFs alongside the physical steps,
related results, and its public and private frames.

## Touched Reserved views

The frozen read-control law preserves public, unique, and local
views. For a live Reserved view its unique clause permits either
conflict bit, non-Disabled ancestors, Disabled immediate
children, and no initialized Active cousin. The call-set clause
separately checks the live call, matching protector strength and
non-Disabled initialized access. Frozen `priv_loc` includes local
and owned Active views. A represented Reserved byte can be
public even when its call table contains a strong ensuring-access
entry.

Lean's `TagView.Mixed.ReservedControl` describes the
activation-ready case. It requires `Reserved false` and Active
ancestors. `Copy.read_distinct_conflicts_reserved` establishes the
precise obstruction at an actual read step. A distinct access
tag cannot touch the writer from the local side. A strict
descendant would have to read through its immediate child,
which the old view makes Disabled. The public accessing tag
and Reserved view have distinct numeric tags by authoritative
kind lookup. A successful foreign read of the live initialized
writer changes it to `Reserved true`, so the activation-ready
clause fails at the same physical lookup.

`Copy.read_reserved_inside` restores `ReadReservedControl`, the
live physical Reserved read slice, from either old conflict bit
and input `StateWF`. The read preserves initialized Reserved,
never newly disables an old well-formed ancestor, keeps any
immediate Disabled child Disabled and cannot make a cousin
Active. Effective-permission WF converts a lazy old cousin into
the non-Active case. `Copy.read_calls` independently preserves
represented ensuring-access entries. This slice uses a live
physical protector. It leaves the general frozen
`bor_state_pre` implication and other unique kinds separate.

`Copy.updating_read_excludes_reserved` shows why the current
directional matcher cannot run that transition. With a
materialized source, `UpdatingEntries` admits stable reads and
the foreign Active-to-Frozen update. Its unconflicted Reserved
case must be stable. `match_freezing_public_wf` now derives the
exclusion using that fact and the old view, with no caller
footprint premise for Reserved. Its world and frame outputs
are unchanged.

`Copy.Example.copy_conflicts_represented_reserved` copies
through the installed prologue's public root, with a live
Reserved view actually represented at the read byte. The
physical successor keeps WF and the strong call entry and
satisfies the read slice. It fails the activation-ready clause
at the conflicted writer. The existing freezing matcher client
still checks the public result and independent private frame.

To match this read with a stable source, a next rule can admit
initialized source `Reserved true` against target
`Reserved false` under a common live protector and foreign
read. The physical results then agree at `Reserved true`.
That direction needs an explicit `UpdatingEntries` arm and a
composite view interpretation admitting the read slice.
Activation readiness would then require separate evidence.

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

- `tree_borrows/defs.v:12–27,35–49,85–125` defines local
  item validity, the inter-item laws, root/heap agreement and
  the fields of physical state WF.
- `tree_borrows/steps_wf.v:30–51,1763–1811` proves effective
  permission WF, restoration after an access and the positive
  and zero read cases. `step_laws/steps_read_write_simple.v:181–184`
  uses physical WF restoration for the source and target.
- `tree_borrows/loc_controlled_laws.v:722–736,782–925` uses
  the actual covered access, preserving unique and local
  views. The Reserved branch is within the unique case.
- `tree_borrows/logical_state.v:147–152,323–349,402–449`
  gives the private domain, ensuring-access checks and
  conditional control, including both Reserved conflict bits.
- `tree_borrows/bor_semantics.v:340–367,452–463` computes
  the foreign Reserved conflict and the protector guard.

General private tag control, writes, EndCall, full
`state_interp`, and adequacy remain separate obligations.
