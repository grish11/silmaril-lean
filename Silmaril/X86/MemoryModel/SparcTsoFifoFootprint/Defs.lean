module

public import Silmaril.X86.MemoryModel.SparcTsoFifo.Defs
public import Silmaril.Semantics.SparcTso.Footprint.Defs

/-!
# FIFO machine states as §3.4 buffered states: definitions

A single-action slice of the correspondence between the FIFO TSO machine
(`Silmaril.X86.MemoryModel.SparcTsoFifo`) and the footprints of Kavanagh–Brookes
([arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4), §3.4,
`Silmaril.Semantics.SparcTso.Footprint`).

* `encode m L` is the buffered state of one thread with memory `m` and FIFO buffer
  `L`: each `x` holds `m x`, and each `x̄` holds `v_n`, where `n = bufCount L x` is the
  number of buffered writes to `x` and `v` is the newest of them (`v₀` when `n = 0`).
* `FpStep a σ σ'`: some footstep `(σ₀, τ) ∈ ⟦a⟧` has `σ₀ ⊆ σ` (graph inclusion,
  the relation `BState.Sub` of the executions development) and `σ' = [σ|τ]`.

`encode` forgets the order of buffered writes to different locations. `Thms.lean`
shows the consequence: every machine action is a footprint step, the converse holds
for reads, buffer writes and `δ`, and fails for global writes, whose footprint
cannot see whether `(x, v)` is the oldest entry.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics.SparcTso BState

universe u

variable {Loc Val : Type u} [DecidableEq Loc]

/-- The number of buffered writes to `x`. -/
def bufCount (L : Buf Loc Val) (x : Loc) : ℕ := (L.filter fun p => p.1 = x).length

/-- The class `v_n` of `x̄`: the newest buffered value with the number of buffered
writes, or `v₀` when nothing is buffered. -/
def bufEntry (L : Buf Loc Val) (x : Loc) : BEntry Val :=
  match Buf.lookup L x with
  | none => .zero
  | some v => BEntry.mk v (bufCount L x)

/-- The buffered state of a thread with memory `m` and buffer `L`. -/
def encode (m : Loc → Val) (L : Buf Loc Val) : BState Loc Val
  | .glob x => some (m x)
  | .buf x => some (bufEntry L x)

/-- A footprint step of `a`: a footstep of `⟦a⟧` whose requirement lies in `σ`,
with effect `σ' = [σ|τ]`. -/
def FpStep (σ : BState Loc Val) (a : Act Loc Val) (σ' : BState Loc Val) : Prop :=
  ∃ s ∈ a.footprint, (∀ l c, s.1 l = some c → σ l = some c) ∧ σ' = upd σ s.2

end Silmaril.X86.MemoryModel.SparcTsoFifo
