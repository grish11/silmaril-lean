module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u

namespace SSA.Pool.CoherentUnion

variable {A F X : Type u} {S : ActSig.{u}}

/-- Replace all returns by bottom. In a pool a principal return then
leaves a live thread at bottom, which prevents joint deadlock. -/
abbrev beforeReturn (b : Tree (thrSigF A F S).R X) : Tree (thrSigF A F S).R X :=
  b.bind (fun _ => ⊥)

end SSA.Pool.CoherentUnion
