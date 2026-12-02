# Example 18 installed-program ownership

The frozen Tree Borrows interpretation stores persistent source and target
program assertions with `gen_sim_prog.v`.  The Lean bridge is
`Simulation.Program`.

`ProgramAuthority` uses an `Agree (DiscreteO Table)` resource for each installed
finite table. `ProgramOwnership` owns the two agree values and is persistent.
`Program.init` allocates these values from the actual tables. `Program.Pair`
keeps the source-indexed `Callee.ProgramRel` contract, so related installed
bodies may differ. `Program.dispatch` derives a target lookup and a related
`Callee.Body` from that contract. `frame_transition` carries this persistent
ownership through any existing physical transition. Instantiating its assertion
with the landed protected writer cleanup transition keeps ownership alongside
publication, `EndCall`, deallocation, and the public return.

The frozen anchors are `tree_borrows/logical_state.v:1480-1489` for the program
components of `state_interp`, `base_logic/gen_sim_prog.v:26-115` for agree
ownership, `simulation/gen_log_rel.v:28-38` for source-indexed program
correspondence, and `tree_borrows/adequacy.v:30-48` for initialization.

The Lean increment covers the finite installed-table authority, source-indexed
lookup, and its compositional framing. It does not package `bor_interp`,
`pub_cid_interp`, taint authority, tag/heap view interpretation, or the full
call-set interpretation into a single `state_interp`. It also does not prove
arbitrary-context behavior, divergence, concurrency, or whole-program
adequacy. The `Program.Pair.contract` is an explicit certified table contract,
not a matched-execution or target-safety premise.
