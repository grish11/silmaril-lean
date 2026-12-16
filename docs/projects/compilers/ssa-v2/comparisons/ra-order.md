# How large is fixed-frame RA refinement?

**[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md)**,
*ssa-v2*, `80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §§7.4(d), 9.5(c,d,g), 11.3.
Section 9.5(g), lines 1618–1622, asks about a greatest precongruence
for the **fixed-frame** order `⊑`. It leaves the observations and
admissible contexts open. With no observations even the universal relation
is compositional. Here are two answers on the original well-formed
[release/acquire machine][ra]. All proofs in [`SSA.RAOrder`][api] are new.

- **Separating composition.** On finitely supported trees, `⊑` is the
  greatest frame-stable relation preserving supported partial and total
  separation triples. It composes on both sides of sequential and
  separating parallel composition. Parallel specifications must be safe on
  their respective parts. In this domain, parallel contract tests
  characterize the order exactly.
- **Shared history.** Allow a peer to access a history in the tested part
  and even two-way agreement in all fixed **and** moving frames fails to
  justify replacement. This happens with distinct view keys, terminating
  operations, and no reachable fault.

## Which observations suffice?

The source [`RefAt c d h`][ref] places a reachable fault of the
specification `d` at the top. Otherwise `c` cannot fault, every nominal
exit of `c` must be an exit of `d`, and possible divergence of `c`
implies possible divergence of `d`. An exit observes the result **and
store** under restriction of private names. Divergence includes reaching
bottom and infinite executions. `Refines c d P` tests `RefAt` at every
compatible extension of every part in `P`.

The [test][defs] uses a finite set D supporting both trees and containing
the input's support. `exitPost D d h` records ordinary pairs of results
and final parts of runs of `d` whose private names avoid D. The post
doesn't receive the private-name set. By equivariance runs can avoid D.
By the no-invention property, names in the support of a resulting pair
outside D are precisely the private ones. Thus this one post can recover
the full nominal exit. It can be infinite even when D is finite.

Claim | Proof and scope
---|---
Singleton test | `exitPost_supported`, `exitPost_triple`, `refAt_iff_exitPost`. A safe specification satisfies its test. Partial correctness detects faults and extra exits. Total correctness detects extra divergence because enabled RA actions never block.
Frames | `diverges_frame_iff` replays even an infinite path in any compatible frame. `refines_iff_refAt` reduces all frames to the bare input if the specification cannot fault there.
Greatest relation | `refAt_iff_contracts`, `refines_iff_contracts`, `refines_frame`, `greatest`. Frame stability means a comparison at h continues to hold at h joined with g. Among such relations, contract preservation is **equivalent** to inclusion in `Refines`. This upper bound needs no composition assumptions on competitors. Test every extension when the specification may fault on the bare part.
Composition | [`Refines.refl/trans`][refthm] give the preorder. `refines_bind` uses a supported specification post and continuation, testing replacements only on the post. [`raW_refines_bind`][ra] allows unrestricted prefixes with globally related continuations. [`refines_dagger`][loop] also applies with equivariance, no invention, supported bodies and posts, and an invariant triple for the specification body.
Parallel contexts | `inter_supported`, `refines_inter` replace both threads under the separating conjunction of the preconditions, in every outer frame. `refines_iff_peers` characterizes refinement of a safe specification by singleton contracts of the scheduled trees with every supported separately safe peer. A finished peer and projection recover the original observation.

## Why the split matters

`shared_history` uses [two zero views and one initialized history][hist].
Reading the initial number m agrees with returning m in isolation.
A writer can publish n ≠ m before the read. The reader may now return n.
The constant program cannot. Both interleavings are safe and cannot
diverge, and the distinction persists in every compatible outer frame.
A moving frame must fit **beside** the part, so it cannot change this
history. This counterexample concerns replacement under an owned
precondition.

The observations here include arbitrary finitely supported predicates on
the exact store. No definability by closed programs, abstraction from
timestamps, or translation to Dvir, Kammar and Lahav's finite trace order
is assumed or proved. See the [RA comparison](ra.md#what-the-orders-compare)
for the other orders and machines.

## Public client

Build with `lake build --wfail +Silmaril.SSA.RAOrder.Thms`. Save the
block as `Client.lean` and run `lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.RAOrder.Thms

open SSA SSA.RAOrder

#print axioms greatest
#print axioms refines_iff_peers

example {c d : Tree (raSig ℕ Unit).R Unit} {h : RA.WStore ℕ Unit}
    (sc : Tree.FinSupp ℕ c) (sd : Tree.FinSupp ℕ d)
    (safe : ¬ (raW ℕ Unit).Faults d h) :
    (raW ℕ Unit).Refines c d {h} ↔ Contracts c d h :=
  (refines_iff_refAt sc sd safe).trans (refAt_iff_contracts sc sd)

example :
    let t := Tree.op (⟨.write, (0, 2, .num 1)⟩ : (raSig ℕ (Val ℕ)).Act)
    let c := Tree.op (⟨.read, (1, 2)⟩ : (raSig ℕ (Val ℕ)).Act)
    let d := Tree.ret (.num 0 : Val ℕ)
    let h := SeparationComparison.History.initial 0 1 2 0
    (raW ℕ (Val ℕ)).Refines c d {h} ∧
      ¬ (raW ℕ (Val ℕ)).RefAt (raWSched.inter t c) (raWSched.inter t d) h := by
  obtain ⟨agree, _, _, _, _, _, no⟩ := shared_history (τ := 0) (ρ := 1) (x := 2)
    (m := 0) (n := 1) (by decide) (by decide) (by decide) (by decide) (SepAlg.join_emp _)
  exact ⟨(Machine.agree_iff_refines.mp agree).1, no⟩
```

[api]: ../../../../../Silmaril/SSA/RAOrder/Thms.lean
[defs]: ../../../../../Silmaril/SSA/RAOrder/Defs.lean
[ref]: ../../../../../Silmaril/SSA/Krishnaswami/Par/Refine/Defs.lean
[refthm]: ../../../../../Silmaril/SSA/Krishnaswami/Par/Refine/Thms.lean
[ra]: ../../../../../Silmaril/SSA/Krishnaswami/Model/RARefine/Thms.lean
[loop]: ../../../../../Silmaril/SSA/RAMovingFrame/Thms.lean
[hist]: ../../../../../Silmaril/SSA/SeparationComparison/History/Thms.lean
