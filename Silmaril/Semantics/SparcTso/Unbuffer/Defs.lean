module

public import Silmaril.Semantics.SparcTso.Buffered.Defs

/-!
# SPARC TSO: well-balanced pomsets and the underlying program order `U`

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1, before Lemma 4.2.

* `Act.IsBufWrite` selects the buffer writes `A_b`.
* `Act.unbuffer` relabels `x̄ := v` as `x := v` and leaves every other label alone.
* `unbuffer P` is the paper's `U(P)`: delete every global write, then relabel the
  buffer writes. Its events are the non-global-write events of `P` (a subtype), so
  the paper's identification of reads and buffer writes of `P` with the
  corresponding events of `U(P)` is the subtype inclusion.
* `Balancing P` is the `ω` of Lemma 4.1: a label-respecting order isomorphism from
  the buffer writes of `P` to its global writes, stated with `Pomset.Iso` between
  `(P↾A_b)` relabelled by `Act.unbuffer` and `P↾A_w`, with `b <_P ω(b)` for every
  buffer write `b`. `WellBalanced P` asserts that one exists.

Lemma 4.1 as printed claims an `ω` for every `P ∈ P_TSO(p)`, finite or not. The
infinite unrolling `I^ω_L` returns the empty buffer whatever is still pending, so
an infinite pomset can keep buffer writes that are never flushed; see
`Silmaril.Semantics.SparcTso.Unbuffer.Thms` for the checked witness and the
corrected statement.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

namespace Act

/-- A buffer write `x̄ := v` (in `A_b`). -/
def IsBufWrite : Act Loc Val → Prop
  | bufWrite _ _ => True
  | _ => False

instance : DecidablePred (IsBufWrite (Loc := Loc) (Val := Val)) := fun a => by
  cases a <;> unfold IsBufWrite <;> infer_instance

/-- `x̄ := v ↦ x := v`; all other labels are unchanged. -/
def unbuffer : Act Loc Val → Act Loc Val
  | bufWrite x v => write x v
  | a => a

end Act

open Pomset

/-- `U(P)`: delete the global writes of `P` and relabel its buffer writes `x̄ := v`
as `x := v`. The events of `U(P)` are the events of `P` that are not global writes. -/
def unbuffer (P : TPomset Loc Val) : TPomset Loc Val :=
  relabel Act.unbuffer (P.delete {a | a.IsWrite})

/-- Lemma 4.1's `ω`: an order isomorphism `P↾A_b → P↾A_w` sending `x̄ := v` to a
global write `x := v` above it. -/
structure Balancing (P : TPomset Loc Val) where
  /-- `ω`, as an isomorphism of `P↾A_b` (relabelled by `x̄ := v ↦ x := v`) with `P↾A_w`. -/
  toIso : Iso (relabel Act.unbuffer (P.restrict {a | a.IsBufWrite})) (P.restrict {a | a.IsWrite})
  /-- Each buffer write precedes its global write. -/
  lt_apply : ∀ b, P.lt b.1 (toIso.toEquiv b).1

/-- `P` is well-balanced: some `ω` as in Lemma 4.1 exists. -/
def WellBalanced (P : TPomset Loc Val) : Prop := Nonempty (Balancing P)

end Silmaril.Semantics.SparcTso
