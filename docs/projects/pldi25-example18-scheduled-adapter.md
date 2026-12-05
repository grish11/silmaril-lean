# Example 18 scheduled suffix adapter

The proof-track seam after #7654 now has a checked scheduled/activation
correspondence at the initialized pointer handoff.

`scheduled_pointer_suffix_iff` proves both directions between
`Entry.Scheduled.Step (Program.denote table)` and the installed
`Activation.Step (Program.denote table)` on `pointerStart`. The forward
direction uses source safety and `Entry.Scheduled.restrict_run`. The reverse
direction uses `Entry.Scheduled.lift_run`, so every actual scheduled suffix
has exactly the replay shape consumed by the framed Iris simulation.

`ready_eq_framed_pointer` identifies the physical post-prologue ready pool with
the `returned := var returned` frame around `pointerStart`.
`framed_pointer_physical_run` lifts the checked installed write-copy, public
copy, EndCall, and return Activation replay through that frame using the shared
frame lifting lemma.

The full empty-main theorem remains open. The remaining composition must split
an arbitrary scheduled target run at the nine-selection prefix, apply the
framed finite eliminator to the active suffix, lift its actual source Replay,
prepend the source prefix, and consume the final caller-frame bind. No
canonical source suffix is introduced here.

Frozen artifact SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
