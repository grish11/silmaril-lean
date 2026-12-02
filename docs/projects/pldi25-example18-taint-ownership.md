# Tree Borrows source taint

`Ownership.Taint` implements the source-only ghost map from frozen
`tag_tainted_interp`. Its authority maps a numeric tag and signed location
to unit. The corresponding discarded fragment is persistent. The
interpretation gives each registered entry its token and the physical
`Disabled` predicate. Insertion allocates a persistent fragment for a new
entry and reuses its token if the entry already exists. Lookup checks the
token against the authority at the same key before recovering physical
evidence.

## Physical meaning

The tag must be strictly below the source tag counter in all cases. There
are three structural alternatives: the allocation is absent, the tag is
absent from a present allocation, or the tag has an inclusive ancestor
disabled in practice at that byte. The last case uses the existing
`ProtectedWrite.DisabledInPractice` interpretation over the projected
tree. It includes both actual Disabled permissions and the frozen lazy
case with a live, initialized Active cousin and a non-interior-mutable
permission. The projection identifies the accessed path by numeric lookup
within the selected block.

`copy_none` rules out the actual sparse one-byte copy, including when the
heap still contains a scalar at the address. An actual Disabled ancestor
rejects the local access. In the lazy cousin case the copy is foreign to
the cousin, whose initialized protected Active permission rejects the
read. Missing allocation and missing tag are handled by the physical
lookup. A missing byte alone is insufficient for taint: a live tree can
cover an offset through its lazy defaults. Conversely the domain invariant
of a valid sparse state makes every byte absent when the block is absent.

## Supported transitions

- An actual literal one-byte integer store preserves every registered
  entry. The proof frames other allocations and offsets. At the selected
  byte it uses the existing disabled-ancestor preservation theorem from
  the actual mapped write, including its lazy-cousin case.
- The same physical store can establish new taint by disabling a
  foreign, non-interior-mutable alias. Registration derives the Disabled
  permission and preserves the source authority and an arbitrary Iris
  frame. The rule applies at the original signed byte address.
- A physical singleton free preserves registered taint. At the deleted
  allocation it replaces a previous witness with the issued-tag,
  absent-allocation case. The rule transports the source interpretation
  without changing the registered token.
- The existing mixed tag-view fixture checks that alias `2` can be copied
  before protected activation. Its physical source store of `19` disables
  the alias, and a second physical source store of `23` preserves the
  taint token. The byte remains allocated and both copies through the
  disabled alias fail. The intermediate let leaves the state unchanged.

The sparse copy projection has no successor for a failed positive copy.
The frozen `ispoison` token interpretation and failed-copy candidate proof
are separate from this checked rejection rule. Literal poison produced by
a store's continuation does not supply taint evidence.

Transport through longer accesses, creation of new allocations or tags,
and call-set changes is open in this slice. In particular, the lazy
protected-cousin case across `EndCall` needs both the access fold and
removal law. The source field is separate from the full borrow world,
guarded whole-table correspondence, and adequacy.

## Frozen anchors

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:740–788,805–824,1507–1532` gives the source
  authority, persistent token, insertion and lookup, interpretation
  placement, and empty initialization.
- `tree_borrows/trees_equal/disabled_in_practice.v:18–53` and
  `disabled_tag_rejects_read_precisely.v:20–115` give the inclusive ancestor,
  lazy cousin, missing-tag/block, and rejection cases.
- `tree_borrows/step_laws/steps_unique.v:404–409` and
  `tree_borrows/trees_equal/trees_equal_preserved_by_access_base.v:312–339`
  give the access preservation obligation.
- `tree_borrows/step_laws/steps_refl_delete.v:57–79` gives the absent-block
  case after deallocation. `steps_refl_endcall.v:125–131` uses the two-phase
  preservation law for protector exit.
- `tree_borrows/step_laws/steps_source_only.v:79–91,150–186` locates the
  commented failed-copy variants. The checked Lean copy rule follows the
  actual executable sparse projection.
