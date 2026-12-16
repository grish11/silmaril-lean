# Allocation over Sail byte memory

The namespace is `Silmaril.Machine.MemInterface.V2.Sail.Alloc`.

## Composition points

* `Ptr = Option Ref` carries a base, generation, offset and permissions.
  `none` is NULL. `Ref.address` is a byte address. Numeric address equality
  does not establish lifetime identity.
* `Heap` pairs the existing partial byte `Mem` with a `Table` of live
  blocks and a fresh generation counter. `Heap.check` checks a reference,
  access mode and span. Other byte operations can reuse it.
* `api` contains the six allocation requests. `memory` checks byte
  loads and stores. `callocAPI` adds a separate checked array allocation.
  These are independent typed Sail interfaces. Use `Extension.sum` to
  add requests, and `Extension.forget` to restrict a model while
  retaining its state. Guards can consult the joint state and issuer.

The public [allocation contract](https://www.sqlite.org/c3ref/free.html)
and [mutex contract](https://www.sqlite.org/c3ref/mutex_alloc.html)
describe separate resource families. Neither a lock key nor a mutex
handle is an allocation reference. The typed SSA foundation is by
[Neel Krishnaswami](../../../../../../NOTICES/KrishnaswamiSSA/README.md).
