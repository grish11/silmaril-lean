# Race undefined behavior on Sail V2

This is an original operational model and Lean development for Silmaril's
[Sail V2 x86 interface](../X86/Bridge/Defs.lean). For the related SSA project,
credit goes to **Neel Krishnaswami** for *ssa-v2*
(`80df7eaef18731316a51ccf036a32b6eb662b033`). The race rules, synchronization
commands and proofs here are new. They make no claim about the semantics of
his calculi. The [existing Sail block lowering](Thms.lean) targets LambdaSSA.
A client with an instruction scheduler can use these results by supplying a
`Control.Program` and a control endpoint criterion.

## What is observed

In the namespace `Silmaril.Machine.MemInterface.V2.Sail.RaceUB`,
`Runs policy P q q' m es u` relates the start `(q,m)` to the observation
`(es,q',u)`. As in [Visible](Visible/Thms.lean), `es` is a finite instruction
word in issue order, including the thread, address, returned or stored bytes
and MFENCE. Private steps and propagation are hidden. The endpoint includes
partial byte memory. Any finite prefix is eligible, including the empty word.
For completion restrict the control endpoint, e.g. to WHILE skip. Apply
identical restrictions and projections when comparing models. No infinite
runs, fairness, progress or termination guarantees are implicit.

## Where the first fault occurs

* The defined baseline of `Runs` is the existing typed Sail SC semantics.
  `Accepts` also works with other memory machines and endpoint projections.
* `sc_fault_iff` characterizes a reachable fault. There is a clean execution
  of `P.run Control.sc Control.noEnv`, then an ordinary racing request offered
  at the reached control state. All previous requests and replies have taken
  place. Issuability means that `P.issue` admits some success-shaped reply.
  Its value is immaterial to the check. Control graphs can filter replies.
* The race takes priority at issue, **before** replying or checking for a hole
  in that last request. On partial memory, even a racing request that would
  otherwise fail may therefore trigger UB. Earlier loads must succeed. An
  error-only offer cannot trigger UB. This is a source-level convention about
  request admission, with no x86 exception semantics.
* A reachable first race makes the whole program undefined for that initial
  state. Every observation of the indicated type is then admitted, even on a
  completion query when the racing path would never terminate. The witnessing
  prefix need not be a prefix of the queried observation. This is a may-fault
  interpretation. Without a fault, `runs_iff_of_no_fault` gives exactly SC.

## What races

`Control.Observes` admits ordinary standalone reads and writes with zero
capability tags, and MFENCE. All such data accesses are **plain** here.
SC accesses use the whole byte span in one step. Base addresses come from
64-bit requests and offsets use natural numbers without wraparound.
Stores can map bytes. `conflicts_iff` proves the overlap check for all widths
and alignments, including zero width. A one-byte overlap suffices. Fences
have no plain bytes. Fetches, atomic halves, RMWs, LFENCE, SFENCE, tagged
accesses and abort replies are outside this successful trace language.
No atomic/ordinary mixed-access theorem is intended.

| Unordered overlapping accesses from distinct threads | `.conflict` | `.writesOnly` |
| --- | --- | --- |
| read/read | defined | defined |
| read/write in either order | UB | defined by the baseline |
| write/write | UB | UB |

For two occurrences in trace order, `HB` is a path along the intervening
operations. It can stay on the same thread or mutex and cross an explicit
synchronization edge in its direction. The online detector records the
reachable channels of each access occurrence, without collapsing repetitions.
`detects_iff` proves its equivalence to the path definition.
`hb_same_thread` and `hb_trans` give thread order and composition.
Without explicit synchronization, `hb_mem` reduces HB to thread identity.
Neither ordinary reads-from nor MFENCE induces a cross-thread edge for
plain-access race detection. WHILE's structural fork/join reuses paths and
introduces no implicit synchronization.

## Explicit synchronization

[Protocol](RaceUB/Protocol/Defs.lean) extends the command sum with unit-reply
operations. `includeMem` preserves each original command and reply.
`Protocol.schedule` uses the typed handler on the extended interface.
Its endpoints include a world of live threads and mutex owners.
Choose initial active threads with `Protocol.initial`. All mutexes start free.

| Operation | Guard beyond active issuer | Additional information flow |
| --- | --- | --- |
| acquire | mutex free | mutex to issuer |
| release | issuer owns mutex | issuer to mutex |
| spawn | child fresh | issuer to child |
| finish | none | none |
| join | target finished | target to issuer |

Thread IDs cannot be reused. Any active thread can join a finished thread
once. Finish leaves any held mutex occupied. Inactive threads cannot even
take private steps. Disabled requests have no transition and create no
edge. Control supplies the child code and the completion criterion.
Synchronization is visible and separate from byte memory. Check protocol
legality via the schedule, since the HB detector alone only processes edges.

## Build

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Checks
```

Import [RaceUB.Thms](RaceUB/Thms.lean) for the public statements.
`visible_prefix` extracts a reachable prefix from a visible schedule.
`clean_or_fault` transfers the first fault when clean prefixes replay on
another baseline. `accepts_of_execution` proves baseline inclusion by that
cut, independently of termination. [Checks](RaceUB/Checks.lean) exercise
both policies, mixed-size overlap, identical occurrences, lock handoff,
blocked operations and thread lifetime.
