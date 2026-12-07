# The raw PDS solver: packer, handoff, prepared query machine

[The packer](pds-pack.md) ends at its handoff `hand` with `Store.queryFrame` on one stack.
[The prepared query machine](pds-store.md) `Store.wProgram` starts from `queryFrame` on its
`cand` stack. [The preflight](pds-preflight.md) runs the semantic validator in front of the
packer. This topic joins the three into **one** `Turing.TM2` program that starts on raw bits.

## The join ([`PackSolver`](../../Silmaril/Computability/Pds/PackSolver/Defs.lean))

`solveProgram F hand` is generic in the front `F`. `F` can be any machine over the packer's
stacks `Pack.PStk` and state `Grammar.St` with a handoff label.

| component | joined form |
| --- | --- |
| stacks | `PStk ⊕ WStk`. The packer's `frame` **is** `wProgram`'s `cand`: every front statement on `frame` acts on `.inr .cand` (`frontStmt`), and the left `frame` slot stays empty. Nothing is copied at the handoff. |
| state | `St × WSt`. The front uses the first component and `wProgram` the second. |
| labels | `Λf ⊕ Option WLbl`: the front's, `wProgram`'s (`some`), and the answer read (`none`). |
| front | `frontStmt (F l)`, except at `hand`, which **only** is retargeted to `wProgram`'s entry `.fg0`. |
| back | `backStmt (wProgram l)`. A halt becomes a jump to the answer read. |
| answer read | pops `wProgram`'s answer token off its key stack into the first state component (`accept` for `bitSym true`), then halts. |

The overhead is exactly two transitions: the handoff and the read. The theorems:

- `stepAux_front` and `stepAux_back`: transition preservation for one statement.
- `front_running`, `front_halted` and `back_run`: exact runs.
- `hand_stacks`: the packer's handoff stacks are `wProgram`'s entry stacks.

`packSolve_run` uses the packer itself as the front. From the packer's raw start, on bits that
`rawQuery` decodes to a `Checker.valid` query with duplicate-free declarations, the joined
machine halts with the exact reachability answer. It takes `fullCost q + asmCost (recsAll q) + 2
+ 2 ^ (129 · (|frame| + 1))` transitions. That is the packer's linear charge, the overhead, and
#7944's `query_reaches_uniform` / `queryCostU_le`.

## The whole raw solver ([`RawSolver`](../../Silmaril/Computability/Pds/RawSolver/Defs.lean))

`rawProgram` is `solveProgram (Preflight.preProgram packDown) (.inr .hand)`: the validator, then
the packer, then the prepared query machine. `rawSolver` packages it as a
`UniformHaltingClock.Program` with input alphabet `Bool`. `rawClock` is `2 ^ (1024 · (|bs| + 1))`.

| theorem | statement |
| --- | --- |
| `rawSolver_reject` | every raw list the validator rejects (odd, truncated, malformed, trailing, or decoding to an invalid query) returns `false` within `Clause.clBound |bs|` |
| `rawSolver_valid` | on a valid decoded query with duplicate-free declarations, it returns the exact reachability answer within `rawClock` |
| `total_le` | the clock covers the validator's polynomial (`clBound L ≤ 2 ^ (6L + 32)`), the packer's `5 · |bs| + 26`, and `2 ^ (129 · (|frame| + 1))` with `2 · |frame| ≤ |bs| + 12` |
| `rawSolver_decides_of_nodup` | on every raw list whose decoded query, if valid, has duplicate-free declarations: halts within `rawClock` with exactly `rawReach bs` |
| `rawSolver_of_frameRuns`, `exptime_rawReach_of_frameRuns` | `Task.rawSolver`, and `Complexity.EXPTIME .binary (natLanguage rawReach)`, from `Task.frameRuns` alone |

Kernel regressions on actual raw bits:

| input | result |
| --- | --- |
| a valid query that reaches the target set | `true` at 3071 transitions |
| the same query about the empty stack | `false` at 2532, decided by `wProgram` |
| an invalid query (queried state not a control root) | `false` at 1483, before the packer runs |
| truncated / trailing odd bit / trailing token | `false` at 26 / 50 / 50 |
| a valid query declaring `inl 0` twice | `true` at 6218: correct, but outside the proved fragment |

## What is open

The whole gap is one named proposition about the prepared query machine. `FrameRun q` says that
`wProgram`, started on the frame of `q`, halts within `2 ^ (129 · (|frame| + 1))` transitions
with an answer token that is the queried configuration's reachability. `Task.frameRuns` asks for
it on **every** valid query. `run_of_nodup` proves it from #7944 when the declarations are
duplicate-free. Everything between the raw bits and that run, and everything after it, is
proved.

`Checker.valid` allows repeated declarations. #7944's discharge of the prepared query's charges
needs `Store.PreparedValid.nodup`, and so does `Store.wordAccepts_of_caps`. On a valid query with
a repeated declaration no theorem gives the answer or the bound, so `RawClass.Task.rawSolver` and
an unconditional `Complexity.EXPTIME` statement for `natLanguage rawReach` are **not** proved yet.
The planned closure leaves the raw language unchanged. A physical stable deduplication of the
declaration records, with each edge's canonical obligation list recomputed, runs before
`wProgram`, and the reachability answer is proved unchanged. No hardness is claimed.
