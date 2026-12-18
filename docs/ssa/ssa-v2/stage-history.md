# SSA-v2 changes after the split edition

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) developed
the following corrections and results. The [edition guide](krishnaswami-76b54c82.md)
describes the endpoint. A claim about an earlier signature in the
notes need not hold for a later one with the same name.

The [pin ledger](../../../tests/ssa/cumulative/stage-pins.tsv) begins at
`f590ad4c` and records the subsequent 56 revisions and their Lean and
notes tree hashes. There are 31 new Lean trees. The
[build-input delta](../../../tests/ssa/cumulative/stage-inputs.tsv)
has 101 additions and 79 edits. The layout document is outside the
compiler inputs. Earlier released imports retain their original names,
definitions and proofs. This edition compares the two endpoints.

## Corrections that affect use of the theorems

| Topic | Earlier problem | Endpoint |
| --- | --- | --- |
| Entry and feedback | `LinkOk` at `53814339` could reuse the ID of an old thread when a result was taken without a run token. | `PreStart.apart` separates live and returned IDs from the old pool, its results and private IDs. |
| Backward simulation | A map to a returned value could not describe the general resumed computation. | `BackLib` binds a tree continuation. `BackHyp` and `FwdHyp` lose the old map parameter. |
| Forward moves | A free lock copy and a handle with no thread entry could invalidate the transfer conditions. | `FwdAtW.cpShare` and `FwdAtW.loose` constrain the states. The private-stop and payload guards remain. |
| Stage readings | The old `later` condition failed after a left continuation. A move can announce extra known names. | Read the head and later-round requirements in `S4Fr`, including the boundary cases. |
| Opaque step | The split and products in `OpqThrOk` at `62eb81ed` allowed collisions at return or fork. | Require disjoint thread and result domains and freshness against the handle domain. |
| Prophecy | An arbitrary related endpoint could change what a stand-in represents. | `PreLink` constrains the matching move. `PreKn.keep` gives stability for surviving pairs. |
| Dirty copies | A parked token did not justify retaining a copy. The copy-dependency test also allows self-reference and cycles. | The parked-token disjunct is gone. The second problem remains. See [S4](krishnaswami-76b54c82.md#s4-preservation-over-a-stage). |

These failure descriptions are the author's analyses in §4.15 of
the refinement notes. The positive claims refer to the endpoint
signatures. A statement of a premise as a Lean proposition and a
proof conditional on it do not prove the premise.

## Intermediate names absent at the endpoint

The following ten public commands were introduced and subsequently
removed inside the range. The ledger tracks named commands. It does
not equate kernels, proofs or intermediate versions of their premises.

| Removed at | Names | Where to look now |
| --- | --- | --- |
| `7dd768b2` | `FonPrivApart`, `fonStop_of`, `fonGiveOk_of` | The environment proofs `fonStop` and `fonGiveOk` do not ask for the extra disjointness proposition. |
| `46a688ce` | `sfw_gate_keep_false`, `fwd_lazy_inf`, `fwdHyp_stageF` | Specialize `sfw_gate_keep_or` to the false predicate. Use `fwd_lazy_fut` with `Sys.fut_false_iff` for the infinite case. `fwdHyp_stage` accepts a marking. Check its equivariance hypothesis. |
| `f556fa20` | `OLTr1`, `OLCh`, `S4Adv`, `StTr` | These were transition specifications. `OLSt`, the `OLMv` cases, `OLCt`, `S4K`, `StMvK` and `StTrK` record how each round advances. |

No extra intermediate import is needed for these uses. The endpoint
does not package the earlier proofs under their old signatures.
