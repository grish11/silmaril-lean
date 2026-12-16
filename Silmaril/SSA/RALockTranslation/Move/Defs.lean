module

public import Silmaril.SSA.RALockTranslation.Separate.Thms

/-! Exact store and ownership effects of a view transfer in Neel
Krishnaswami's well-formed RA machine. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine

variable {A : Type} [DecidableEq A] [Infinite A]
  {l τ n x : A} {U T : View A} {H : Hist A (Val A)} {v : Val A}
  {w z : WStore A (Val A)}

/-- Fork the source and join the temporary copy into the destination. -/
def CopyJoin (src dst : A) (w : WStore A (Val A)) (n : A) (z : WStore A (Val A)) : Prop :=
  ∃ p, (raW A (Val A)).Step (Tree.op ⟨.fork, src⟩) w {n} (Tree.ret n) p ∧
    (raW A (Val A)).Step (Tree.op ⟨.join, (dst, n)⟩) p ∅ (Tree.ret ()) z

end SSA.RALockTranslation
